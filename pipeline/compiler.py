"""
Coq compilation pipeline for AdaSHiP.

Focused on the Phase-3 use case: compile `lib/*.v`, `<func>_goal.v`,
`<func>_proof_auto.v`, `<func>_proof_manual.v` with the project's full
loadpath so the agent's ``rocq_compile`` / ``compile_coq`` calls resolve
``From <prefix>.VC.code Require Import <func>_goal.``.

Derived from verify-agent/pipeline/compiler.py but trimmed to drop the
symbolic-execution / preprocessing steps that only matter to Phases 1–2.
"""
from __future__ import annotations

import logging
import re
import subprocess
import time
from dataclasses import dataclass
from pathlib import Path

log = logging.getLogger(__name__)


@dataclass
class CompileResult:
    success: bool
    stdout: str = ""
    stderr: str = ""
    elapsed_sec: float = 0.0


def _run(cmd: list[str], timeout: int = 600, cwd: str | None = None) -> CompileResult:
    t0 = time.time()
    try:
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout, cwd=cwd)
        elapsed = time.time() - t0
        return CompileResult(
            success=r.returncode == 0,
            stdout=r.stdout,
            stderr=r.stderr,
            elapsed_sec=round(elapsed, 2),
        )
    except subprocess.TimeoutExpired:
        return CompileResult(success=False, stderr=f"Timeout after {timeout}s")
    except FileNotFoundError as e:
        return CompileResult(success=False, stderr=str(e))


@dataclass
class VerificationProject:
    """A verification project's directory layout + Coq loadpath."""
    verify_root: Path
    sl_dir: Path = Path("")
    coqbin: str = ""
    compile_timeout: int = 600
    coq_logic_prefix: str = ""
    strategy_coq_prefix: str = ""

    def __post_init__(self) -> None:
        if not self.coq_logic_prefix:
            self.coq_logic_prefix = self.verify_root.name or "Verify"
        if not self.strategy_coq_prefix:
            self.strategy_coq_prefix = f"{self.coq_logic_prefix}.VC.strategy"

    @property
    def lib_dir(self) -> Path:
        return self.verify_root / "lib"

    @property
    def vc_dir(self) -> Path:
        return self.verify_root / "VC/code_proof"

    @property
    def strategy_vc_dir(self) -> Path:
        return self.verify_root / "VC/strategy_proof"

    def proof_manual_files(self) -> list[Path]:
        """Return all manual proof shards under ``VC/code_proof``.

        Besides ``foo_proof_manual.v``, generated datasets may split one
        function across ``foo_proof_manual1.v`` ... ``manualN.v``.
        """
        if not self.vc_dir.exists():
            return []
        return sorted(self.vc_dir.glob("**/*_proof_manual*.v"))

    def strategy_proof_files(self) -> list[Path]:
        """Return every ``*_strategy_proof.v`` under ``VC/strategy_proof``.

        These carry ``Admitted.`` lemmas for the strategy module (e.g.
        ``char_array_strategyN_correctness``) and are first-class proof
        targets alongside ``_proof_manual.v``.
        """
        if not self.strategy_vc_dir.exists():
            return []
        return sorted(self.strategy_vc_dir.glob("*_strategy_proof.v"))

    def pending_proof_files(self) -> list[Path]:
        """All Coq files that may still contain ``Admitted.`` to be proved.

        Order: strategy proof files first (they're dependencies of code goal
        files), then manual proof files.
        """
        return self.strategy_proof_files() + self.proof_manual_files()

    def is_strategy_proof(self, path: Path) -> bool:
        try:
            return path.is_relative_to(self.strategy_vc_dir)
        except AttributeError:
            # Python <3.9 fallback, unreachable on 3.12 but defensive
            return str(path).startswith(str(self.strategy_vc_dir))

    def goal_file_of(self, proof_path: Path) -> Path:
        """Return the companion ``*_goal.v`` for any ``*_proof*.v`` file.

        * ``foo_proof_manual.v`` → ``foo_goal.v``
        * ``foo_proof_manual3.v`` → ``foo_goal.v``
        * ``bar_strategy_proof.v`` → ``bar_strategy_goal.v``
        """
        name = proof_path.name
        manual = re.fullmatch(r"(?P<base>.+)_proof_manual\d*\.v", name)
        if manual:
            goal = manual.group("base") + "_goal.v"
        elif name.endswith("_proof.v"):
            goal = name[: -len("_proof.v")] + "_goal.v"
        else:
            goal = name[:-2] + "_goal.v"
        return proof_path.parent / goal

    def func_name_of(self, proof_path: Path) -> str:
        """Return a unique identifier for a proof file.

        * ``VC/code_proof/foo_proof_manual.v`` → ``foo``
          (``foo/bar_proof_manual.v`` → ``foo/bar``)
        * ``VC/strategy_proof/bar_strategy_proof.v`` → ``strategy/bar_strategy``

        The leading ``strategy/`` keeps strategy-side func names from colliding
        with identically-named code-side funcs in the idea store.
        """
        if proof_path.is_relative_to(self.strategy_vc_dir):
            rel = proof_path.relative_to(self.strategy_vc_dir)
            stem = rel.with_suffix("").as_posix()
            if stem.endswith("_proof"):
                stem = stem[: -len("_proof")]
            return f"strategy/{stem}"
        if proof_path.is_relative_to(self.vc_dir):
            rel = proof_path.relative_to(self.vc_dir)
            stem = rel.with_suffix("").as_posix()
            manual = re.fullmatch(r"(?P<base>.+)_proof_manual\d*", stem)
            if manual:
                return manual.group("base")
            if stem.endswith("_proof"):
                return stem[: -len("_proof")]
            return stem
        # Fallback: just use the stem of the file
        return proof_path.with_suffix("").name


class VerifyPipeline:
    """Runs coqc with the project's loadpath; supports prebuild + cleanup."""

    def __init__(self, project: VerificationProject):
        self.project = project
        self.root = project.verify_root
        self.timeout = project.compile_timeout
        self.coqc = f"{project.coqbin}coqc" if project.coqbin else "coqc"

    @property
    def coq_flags(self) -> list[str]:
        """Build -R flags mirroring the StringLib_Verify _CoqProject layout.

        If ``sl_dir`` is empty we only set the project-local flags; callers
        can then rely on the project's ``_CoqProject`` file for the external
        libraries.
        """
        flags: list[str] = []
        sl = str(self.project.sl_dir)
        if sl and Path(sl).exists():
            if not sl.endswith("/"):
                sl += "/"
            flags += [
                "-R", f"{sl}SeparationLogic", "SimpleC.SL",
                "-R", f"{sl}unifysl", "Logic",
                "-R", f"{sl}Asrtdef", "SimpleC.ASRT",
                "-R", f"{sl}AuxiFun", "SimpleC.ASRTFUN",
                "-R", f"{sl}Cdef", "SimpleC.CSE",
                "-R", f"{sl}sets", "SetsClass",
                "-R", f"{sl}compcert_lib", "compcert.lib",
                "-R", f"{sl}auxlibs", "AUXLib",
                "-R", f"{sl}test", "SimpleC.PT",
                "-R", f"{sl}examples", "SimpleC.EE",
                "-R", f"{sl}StrategyLib", "SimpleC.StrategyLib",
                "-R", f"{sl}MonadLib", "StateMonad",
                "-R", f"{sl}MonadLib/monadnrm", "StateMonad.monadnrm",
                "-R", f"{sl}MonadLib/monaderror", "StateMonad.monaderror",
                "-R", f"{sl}fixedpoints", "FP",
                "-R", f"{sl}Common", "SimpleC.Common",
                "-R", f"{sl}CoreLang", "SimpleC.CoreLang",
                "-R", f"{sl}Frontend", "SimpleC.Frontend",
            ]
        root = str(self.root)
        prefix = self.project.coq_logic_prefix
        flags += [
            "-R", f"{root}/lib", f"{prefix}.lib",
            "-R", f"{root}/VC/code_proof", f"{prefix}.VC.code",
            "-R", f"{root}/VC/strategy_proof", self.project.strategy_coq_prefix,
        ]
        return flags

    def compile_coq_file(self, v_file: str) -> CompileResult:
        cmd = [self.coqc] + self.coq_flags + [v_file]
        log.info("coqc: %s", v_file)
        return _run(cmd, timeout=self.timeout, cwd=str(self.root))

    def compile_coq_source(self, source: str, extra_flags: list[str] | None = None,
                           timeout: int | None = None) -> CompileResult:
        """Write ``source`` to a temp .v file inside verify_root and compile it."""
        import tempfile
        tmp = tempfile.NamedTemporaryFile(
            suffix=".v", mode="w", delete=False,
            dir=str(self.root), encoding="utf-8",
        )
        try:
            tmp.write(source)
            tmp.flush()
            tmp_path = Path(tmp.name)
        finally:
            tmp.close()

        try:
            flags = self.coq_flags + list(extra_flags or [])
            cmd = [self.coqc] + flags + [str(tmp_path)]
            r = _run(cmd, timeout=timeout or self.timeout, cwd=str(self.root))
        finally:
            self._cleanup_artifacts(tmp_path)
        return r

    @staticmethod
    def _cleanup_artifacts(path: Path) -> None:
        import shutil
        base = path.with_suffix("")
        for ext in (".v", ".vo", ".vok", ".vos", ".glob", ".aux", ".vio", ".timing"):
            try:
                base.with_suffix(ext).unlink(missing_ok=True)
            except OSError:
                pass
        native = Path(str(base) + ".coq-native")
        if native.is_dir():
            try:
                shutil.rmtree(native, ignore_errors=True)
            except OSError:
                pass
        aux_hidden = path.parent / f".{path.stem}.aux"
        try:
            aux_hidden.unlink(missing_ok=True)
        except OSError:
            pass

    def prebuild_dependencies(
        self, proof_path: Path | None = None, *, func_name: str = ""
    ) -> CompileResult:
        """Compile every ``.v`` file that ``proof_path`` transitively Requires.

        Full build order:

        1. ``lib/*.v``
        2. ``VC/strategy_proof/*_strategy_goal.v`` (all of them)
        3. ``VC/strategy_proof/*_strategy_proof.v`` (all of them except
           the currently-targeted one, since we'll be interactively editing
           that file)
        4. ``VC/code_proof/<func>_goal.v`` + ``<func>_proof_auto.v``
           (only when the target lives in ``code_proof``)

        ``proof_path`` takes precedence; ``func_name`` is accepted for
        backwards compatibility and maps to
        ``VC/code_proof/<func>_proof_manual.v``.
        """
        if proof_path is None and func_name:
            proof_path = self.project.vc_dir / f"{func_name}_proof_manual.v"

        targets: list[Path] = []
        if self.project.lib_dir.exists():
            targets.extend(sorted(self.project.lib_dir.glob("*.v")))

        # strategy goal.v must be built before any strategy proof.v (and
        # before any code goal.v that Requires them).
        strat_dir = self.project.strategy_vc_dir
        if strat_dir.exists():
            targets.extend(sorted(strat_dir.glob("*_strategy_goal.v")))
            for p in sorted(strat_dir.glob("*_strategy_proof.v")):
                if proof_path is not None and p.resolve() == proof_path.resolve():
                    continue  # skip the file we're about to prove
                targets.append(p)

        # Only build func-specific files when the target is under code_proof.
        # These files transitively depend on strategy proof modules.  A
        # recently solved strategy proof updates its .vo without changing the
        # code goal's source mtime, so mtime-on-self is not enough; force these
        # code-side generated files to rebuild whenever we prepare a code proof.
        force_targets: set[Path] = set()
        if proof_path is not None and self.project.vc_dir in proof_path.parents:
            fname = proof_path.name
            manual = re.fullmatch(r"(?P<base>.+)_proof_manual\d*\.v", fname)
            if manual:
                stem = manual.group("base")
            elif fname.endswith("_proof.v"):
                stem = fname[: -len("_proof.v")]
            else:
                stem = proof_path.with_suffix("").name
            for candidate in (f"{stem}_goal.v", f"{stem}_proof_auto.v"):
                p = proof_path.parent / candidate
                if p.exists():
                    targets.append(p)
                    force_targets.add(p.resolve())

        if not targets:
            return CompileResult(True, stdout="(no Phase-3 dependencies found)")

        elapsed_total = 0.0
        built: list[str] = []
        skipped: list[str] = []
        for v in targets:
            vo = v.with_suffix(".vo")
            if (
                v.resolve() not in force_targets
                and vo.exists()
                and vo.stat().st_mtime >= v.stat().st_mtime
            ):
                skipped.append(v.name)
                continue
            rel = v.relative_to(self.root) if v.is_relative_to(self.root) else v
            r = self.compile_coq_file(str(rel))
            elapsed_total += r.elapsed_sec
            if not r.success:
                return CompileResult(
                    success=False,
                    stdout=f"built={built}; skipped={skipped}; failed_on={v.name}\n{r.stdout[-1500:]}",
                    stderr=r.stderr[-3000:],
                    elapsed_sec=round(elapsed_total, 2),
                )
            built.append(v.name)
        return CompileResult(
            success=True,
            stdout=f"built={built}; skipped={skipped}",
            elapsed_sec=round(elapsed_total, 2),
        )

    def prebuild_phase3_dependencies(self, func_name: str) -> CompileResult:
        """Backward-compatible shim for code-side prebuilds."""
        return self.prebuild_dependencies(func_name=func_name)

    # ------------------------------------------------------------------
    # Manual-file inspection
    # ------------------------------------------------------------------

    _THEOREM_RE = re.compile(
        r"^\s*(?:Theorem|Lemma|Proposition|Corollary|Fact|Example|Remark)\s+"
        r"([A-Za-z_][A-Za-z0-9_']*)\b",
        re.MULTILINE,
    )
    _ADMITTED_RE = re.compile(r"^\s*Admitted\.", re.MULTILINE)

    def list_manual_theorems(self, func_name: str) -> list[str]:
        """Return names of theorems ending in ``Admitted.`` in the manual file."""
        manual_file = self.project.vc_dir / f"{func_name}_proof_manual.v"
        if not manual_file.exists():
            return []
        text = manual_file.read_text(errors="replace")
        theorems = [(m.group(1), m.start()) for m in self._THEOREM_RE.finditer(text)]
        if not theorems:
            return []
        admitted_positions = [m.start() for m in self._ADMITTED_RE.finditer(text)]
        results: list[str] = []
        for adm_pos in admitted_positions:
            best: tuple[str, int] | None = None
            for name, pos in theorems:
                if pos < adm_pos and (best is None or pos > best[1]):
                    best = (name, pos)
            if best is not None:
                results.append(best[0])
        return results

    def cleanup_temp_files(self) -> list[str]:
        """Delete .aux, .glob, .vo, .vok, .vos files under project dirs."""
        removed: list[str] = []
        for pattern in ("*.glob", "*.vo", "*.vok", "*.vos", ".*.aux"):
            for d in (self.project.vc_dir, self.project.strategy_vc_dir, self.project.lib_dir):
                if not d.exists():
                    continue
                for f in d.glob(pattern):
                    try:
                        f.unlink()
                        removed.append(str(f))
                    except OSError:
                        pass
        return removed
