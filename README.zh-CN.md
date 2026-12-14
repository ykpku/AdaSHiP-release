# AdaSHiP

**AdaSHiP：面向操作系统验证条件的自适应骨架检查层级证明智能体**

[English](README.md)

AdaSHiP 是一个基于大语言模型的智能体，用于证明分离逻辑程序验证所产生的
Rocq/Coq 验证条件（VC），重点面向上下文繁重的操作系统 VC（例如 LOS-VeriBench
中 OpenHarmony LiteOS-M 内核的 VC）。它不是一次生成整段证明再看 `coqc` 报错，
而是通过 [rocq-mcp](https://github.com/LLM4Rocq/rocq-mcp) 与 Rocq 交互，在一份
显式、可修订的计划指导下逐步推进证明。

## 方法概览

AdaSHiP 的核心是一个**递归证明单元**，它有两种模式，由 LLM **分诊器**针对每个
目标自主选择：

- **直接模式。** **architect agent** 先起草分步的自然语言证明计划，**action agent**
  根据当前真实的 Rocq 证明状态把计划步骤翻译成 tactic。每一步之后，architect agent
  比较预期状态与实际状态，决定前进、修订计划、让 action agent 重试，还是回退到更早的步骤。
- **层级模式。** 对困难目标，architect agent 生成一个**证明骨架**：一段真实的 tactic
  脚本，其中各子义务写成 `assert (Hk : P) by admit.` 形式的洞。必须先让 Rocq 接受
  整个骨架（洞全部 admit 时能关闭所有目标），才会开始证明各个洞，因此每个子定理的
  接口以及它们如何组合回原目标都经过了机器检查。随后每个洞交给新的证明单元，后者
  同样在两种模式之间分诊，直到达到递归深度上限。各个洞并行证明，每证完一个立即持久化。
- **模式记忆与引理检索。** AdaSHiP 从已完成的证明中提炼*计划模式*、*失败模式*和
  *引理知识*，在同一模块的 VC 之间复用；并通过在当前会话中执行 Rocq `Search` 查询
  来检索所需的引理和定义。

只有当最终脚本以 `Qed` 结尾、不含 `admit`/`Admitted`、且文件能被 `coqc` 重新编译
通过时，定理才算证明成功。

### 论文术语与代码命名对照

代码早于论文术语成型，对应关系如下。

| 论文 | 代码 |
|------|------|
| 模式分诊器 | `Decomposer.triage`（`agents/decomposer.py`） |
| architect agent（规划、诊断） | `IdeaAgent`（`agents/idea_agent.py`），skill `idea`、`idea-judge` |
| architect agent（骨架生成） | `Decomposer.propose_skeleton`，skill `decompose` |
| action agent | `ProveAgent`（`agents/prove_agent.py`），skill `prove` |
| 证明单元、直接模式循环、回退 | `Orchestrator._prove_theorem`（`agents/orchestrator.py`） |
| 层级模式 | 代码中称为 "CHiP"：`Orchestrator._prove_theorem_chip`、`_verify_skeleton`、`_solve_hole`、`_decompose_hole`；配置段 `chip` |
| 模式记忆 | `memory/`（`proof_pattern`、`failure_pattern`、`lemma_knowledge` 卡片） |
| 基于 `Search` 的引理检索 | `rocq_query` 工具（`tools/coq_tools.py`）及编排器中的查询处理 |

## 环境要求

- Python 3.11 及以上
- Coq/Rocq（`coqc`）以及 [coq-lsp](https://github.com/ejgallego/coq-lsp) 提供的 `pet`
  （开发时使用 Coq 8.18 与 coq-lsp 0.2.3）。`coqc`/`pet` 必须与编译目标项目 `.vo`
  文件的是同一套构建。
- [rocq-mcp](https://github.com/LLM4Rocq/rocq-mcp)
- OpenAI 兼容或 Anthropic 的 LLM 接口
- 目标验证项目及其工具链（LOS-VeriBench 需要 QCP `verificationtool`，含
  `SeparationLogic`、`AUXLib` 等）

## 安装

```bash
git clone <this-repo> AdaSHiP && cd AdaSHiP
pip install -r requirements.txt

git clone https://github.com/LLM4Rocq/rocq-mcp.git
pip install -e ./rocq-mcp
which rocq-mcp pet coqc     # 三者都必须能找到
```

`mcp_client/_pytanque_compat/` 会被自动注入 rocq-mcp 子进程，用于修补 pytanque 0.2.2
与 pet >= 0.2.3 之间 `Position` 序列化不一致的问题。

## 配置

```bash
cp config.example.yaml config.yaml
export LLM_API_KEY=...        # 或 DEEPSEEK_API_KEY
```

然后编辑 `config.yaml`，至少需要设置：

- `llm.*`：接口地址、模型和格式（`openai` 或 `claude`）。模板默认使用 DeepSeek-V4-Pro，
  并以注释形式给出了其他服务商的写法。
- `paths.verify_root`、`paths.verificationtool_root`、`paths.coq_logic_prefix`：
  待证明的项目及其工具链。
- `rocq_mcp.command` / `rocq_mcp.env`：当 `rocq-mcp` 或 `pet` 不在 `PATH` 上时设置。
- `parallel.workers`：每个 worker 都会启动一个加载整个项目的 `pet` 进程，请按机器配置设置。

模板中 `eval` 和 `chip` 两段的取值就是论文实验所用的参数。

配置优先级从高到低：

1. 环境变量：密钥用 `LLM_API_KEY` / `DEEPSEEK_API_KEY`；任意配置项可用
   `PROVER_<SECTION>_<KEY>` 覆盖（例如 `PROVER_PARALLEL_WORKERS=8`）。
2. 与所选配置文件同目录的 `config.local.yaml`（已被 git 忽略，适合放本机路径或密钥）。
3. `--config` 指定的文件，未指定时为 `~/.prover-agent/config.yaml`。
4. `config/settings.py` 中的内置默认值。

YAML 值中的 `${VAR}` 会从环境变量展开。不要把 API 密钥提交到仓库；`config.yaml`
和 `config.local.yaml` 均已被 git 忽略。

## 目标项目结构

```
<verify_root>/
├── _CoqProject                       # 逻辑前缀，例如 -R . LOS_Verify
├── lib/*.v
└── VC/
    ├── strategy_proof/
    │   ├── <name>_strategy_goal.v
    │   └── <name>_strategy_proof.v   # strategy VC（Admitted 引理）
    └── code_proof/**/
        ├── <func>_goal.v
        ├── <func>_proof_auto.v
        └── <func>_proof_manual*.v    # code VC（Admitted 引理）
```

`*_strategy_proof.v` 与 `*_proof_manual*.v` 中仍以 `Admitted.` 结尾的引理都是证明目标。

## 使用

### 批量证明

```bash
python run.py --config config.yaml --dry-run          # 列出待证明文件
python run.py --config config.yaml --report out.json  # 证明全部文件
```

| 选项 | 说明 |
|------|------|
| `--config <file>` | 配置文件 |
| `--verify-root <dir>` | 覆盖 `paths.verify_root` |
| `--func <name>` | 只处理 `<name>_proof_manual.v`（或 `strategy/<name>`） |
| `--file <abs-path>` | 只处理单个证明文件 |
| `--parallel N` | 并行证明栈数量（覆盖 `parallel.workers`） |
| `--theorem-timeout S` | 单次定理尝试的墙钟秒数（覆盖 `eval.theorem_timeout`） |
| `--skip-prebuild` | 复用已有 `.vo` 文件 |
| `--stop-on-failure` | 第一个文件失败即停止 |
| `--report out.json` | 输出按文件/定理组织的结构化结果 |
| `--log-file <file>` | 结构化运行日志（默认 `<report>.log`） |
| `--no-progress` | 关闭实时进度条 |
| `-v` | 详细日志 |

证明开始前，父进程会先统一编译依赖（`lib/*.v`、strategy goal、`<func>_goal.v`、
`<func>_proof_auto.v`）。开启 `parallel.two_phase: true` 时，先并行证明所有 strategy
文件并重建其 `.vo`，再基于已证明的 strategy 引理证明 code 文件。

### 交互式 CLI

```bash
python cli.py --config config.yaml
```

```
adaship> list                       # 待证明文件及其 Admitted 定理
adaship> prove <func> [theorem]
adaship> show <func> [theorem]      # 查看已保存的证明计划
adaship> prove-all
adaship> config                     # 查看解析后的配置（密钥已打码）
adaship> verbose on|off
adaship> exit
```

## 输出

- **证明**：只有在文件中所有定理都处理完、Rocq 会话关闭之后，才把 `Admitted.`
  替换为 `Proof. ... Qed.` 写回 `.v` 文件。最后再用 `coqc` 检查一遍；被编译器拒绝的
  定理会被重置为 `Admitted.` 并重新证明（`eval.max_final_compile_repairs`），
  保证磁盘上的文件始终可编译。
- **证明计划**：以可编辑的 Markdown 保存在 `<verify_root>/proof_ideas/<func>/<theorem>.md`，
  包含步骤历史、骨架及其洞，以及一段机器可读的 JSON。中断后重跑会从这些文件续证，
  并复用已证明的洞。
- **报告**：`--report` 输出 JSON 汇总；运行中会记录 `chip.triage`、
  `chip.skeleton_verified`、`chip.hole_done`、`chip.salvage`、`chip.done` 等结构化事件。

## 模式记忆

记忆保存在 `memory.root`（默认 `~/.prover-agent/memory`），初始为空。证明过程中，
AdaSHiP 会写入候选卡片（证明模式、失败模式、引理知识），用 SQLite/ChromaDB 索引引理
知识，并把相关卡片附到后续提示中。并行 worker 使用隔离的副本，结束时合并回共享库
（`parallel.merge_memory_back`）。候选卡片可用以下命令审查：

```bash
python memory_admin.py --config config.yaml list-pending
python memory_admin.py --config config.yaml promote <memory-id> --confidence 7.5
python memory_admin.py --config config.yaml reject <memory-id> --reason "too vague"
```

设置 `memory.enabled: false` 可关闭记忆。

## Skills

`skills/*/SKILL.md` 是各智能体的领域知识卡片和提示片段（规划模板、tactic 指南、
骨架规则、参考证明），通过渐进式披露加载，并依据 front matter 路由到对应智能体，
详见 [`skills/README.md`](skills/README.md)。skill 文本和部分提示词以中文为主，
按实验时的原样发布，因为翻译会改变智能体的行为。

## 目录结构

```
agent.py                 build_agent() 与顶层入口
run.py                   批量入口
cli.py                   交互式 REPL
memory_admin.py          记忆审查 CLI
agents/
  orchestrator.py        证明单元：直接模式循环、回退、层级模式、结果写回
  idea_agent.py          architect agent：规划、评估、修订
  prove_agent.py         action agent：生成下一条 tactic
  decomposer.py          分诊、骨架生成/解析/组装
core/                    skill 加载、提示预算、遥测
config/settings.py       分层配置与默认值
mcp_client/              rocq-mcp stdio 客户端与 pytanque 兼容补丁
pipeline/                coqc 管道、预构建、并行调度、进度条
memory/                  模式记忆的存储、检索、抽取、维护
storage/idea_store.py    证明计划/目标树持久化
tools/                   LLM 客户端、Coq、文件与证明工具
knowledge/               可选的 ChromaDB 向量库
skills/                  智能体 skills
tests/                   单元测试（不需要 Coq 或 LLM）
```

## 测试

```bash
python -m pytest tests
```

单元测试对 Rocq 和 LLM 做了 mock，约一秒内跑完。

## 许可证

Apache License 2.0，见 [LICENSE](LICENSE)。Copyright 2026 YANGKAI, ZGCLAB。
