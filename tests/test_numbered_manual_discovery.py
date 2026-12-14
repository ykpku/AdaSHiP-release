from pathlib import Path

from pipeline.compiler import VerificationProject


def test_numbered_manual_shards_are_discovered_and_share_goal(tmp_path: Path) -> None:
    project = VerificationProject(tmp_path)
    task = tmp_path / "VC" / "code_proof" / "task"
    task.mkdir(parents=True)

    regular = task / "foo_proof_manual.v"
    shard1 = task / "foo_proof_manual1.v"
    shard5 = task / "foo_proof_manual5.v"
    unrelated = task / "foo_proof_auto.v"
    for path in (regular, shard1, shard5, unrelated):
        path.write_text("", encoding="utf-8")

    assert project.proof_manual_files() == [regular, shard1, shard5]
    assert project.goal_file_of(regular) == task / "foo_goal.v"
    assert project.goal_file_of(shard1) == task / "foo_goal.v"
    assert project.goal_file_of(shard5) == task / "foo_goal.v"
    assert project.func_name_of(shard5) == "task/foo"
