---
name: vc-refinement-judging
description: idea-judge 专用：对 prove-agent 的 tactic 输出与 plan 步骤是否合规做 verdict（accept / retry_tactic / revise_idea）。
agents: [idea-judge]
when_to_use: |
  prove-agent 提交 tactic 并由 rocq-mcp 返回新 state 后，由 orchestrator 调用 idea-agent 的 judge 角色。
  本 skill 只负责判定，不负责生成新 step list（生成 step list 由 vc-refinement-planning 负责）。
priority_base: 10
triggers:
  - type: always
    priority: 20
---

# VC Refinement Judging

这个 skill 是给 **idea-judge** agent 用的。它**不**负责重新规划 plan，只回答一个问题：当前这条 tactic 能不能 accept？如果不能，是 `retry_tactic` 还是 `revise_idea`？

> 完整的规划纪律 / 模板 / lemma 搜索策略**不重复**，由配套的 `vc-refinement-planning` skill 提供。
> 本 skill **不主动**加载 `planning-templates.md`、`lemma-search-policy.md`、`refinement-proof-tactics.md` 这类详细资料；只在 prove-agent 输出明显违规、需要援引具体反例条款时才按需加载。

## 1. Verdict 决策树

判定按下列顺序短路：

1. **proof_finished == True 且 state 没有 ambiguity**：直接 `accept`，不再追问。
   注意「当前无剩余 goal」**不等于**整条定理证完——可能只是某个 `assert` 子证明
   刚闭合、焦点即将回到外层目标。只有 rocq-mcp 明确报告 proof_finished 才算完成。
2. **state 显示 step 推进了一步且与 expected_state_change 一致**：`accept`。
3. **rocq-mcp 报错**（state 非 no-goals 且 `error` 非空）：
   - 错误明显是「typo / 拼错的 tactic 名 / 拼错的 lemma 名」：`retry_tactic` 给出修正 hint。
   - 错误是 unification 失败、Cannot find the head pattern、Tactic failure：进入 §2 抽象层校验。
   - 错误是「lemma 不存在 / Search 无结果」：`revise_idea` 让 plan 转入「在已有 H 上反向消去」或「重新搜索」。
4. **state 不变但 prove-agent 不报错**（典型：`idtac` / 一连串 `Search` / `Check` / `Print`）：
   - 如果 step 的 `search_query` **非空**且 prove-agent 的 tactic 与之等价：`accept`，等待下一轮。
   - 如果 step 的 `search_query` **为空**但 prove-agent 主动发起 query：进入 §3「计划外 Search」规则。
5. **state 推进但偏离了 plan 的 expected_state_change**：`revise_idea`，并在 `revised_step` 里更新 description 适配新 state。

## 2. safeExec 抽象层校验（**核心**）

如果当前 step 涉及 `safeExec` / refinement / mixed VC，并且 prove-agent 的 tactic 触发了下面任一**抽象层撕开**模式，应**强制** `revise_idea`，不允许继续 `retry_tactic`：

| 反模式 | 例子 | 应给的修正方向 |
|---|---|---|
| 主动 unfold safeExec 抽象层 | `unfold safeExec in *.` / `unfold safeExec in H.` / `unfold safe in H.` | 退到 unfold 之前；改成在 H 上用 `eapply safeExec_bind in H as (X' & ? & ?)` / `safe_choice_l/r H` |
| 主动 destruct safeExec 假设 | `destruct H as [sigma [HLast Hsafe]].` | 退到 destruct 之前；H-destructuring 链不需要拆 sigma witness |
| 在 safeExec 上 exists sigma | `exists sigma; split.` 后试图证 `safe σ ...` | 不要降到 `safe` 关系语义；用 `safeExec_*` 抽象规则 |
| 把 safeExec_bind 反向用在 goal 上 | `eapply safeExec_bind.` 接着试图拼目标 | `safeExec_bind` 是消去方向；正确：`eapply safeExec_bind in H_exec as (X' & ? & ?)` |
| 凭空 assert 一个 safeExec | `assert (Hbind : safeExec P (bind c1 c2) X). { ... }` —— 上下文里**已经**有相同 X 的 safeExec | H-destructuring 优先：用 `revert H_exec; apply safeExec_proequiv; prog_nf` 把目标连接到现有 H |
| 过早 safeExec_proequiv | 当前 goal 仍是 `safeExec P (x <- atomic_xxx;; k x) X`，上下文已有 `H_exec : safeExec P (Wrapper ... retval) X`，但还没 `safeExec_bind in H_exec` / `safe_choice_* H_exec` 就直接 `revert H_exec; apply safeExec_proequiv` | `revise_idea`：先在 H 上执行 wrapper unfold → `safeExec_bind in H` → choice/test 分支 → continuation application；`safeExec_proequiv` 只能最后收尾 |
| entailment 层混合过早 proequiv | 当前还在 `EX ...` / `[| safeExec ... |] && spatial` entailment 层，却把 `Exists ...; entailer!. revert H_exec; apply safeExec_proequiv` 合在一步；且 H 仍是 wrapper safeExec | `revise_idea`：先单独完成 `Exists ...` 与 `entailer!.`，进入纯 safeExec 目标后，再开始 H-destructuring；不要把 witness、entailer 和 proequiv bridge 合并成一步 |
| 试图找不存在的 `safe_step` / `safe_bind` | 错误信息含 `safe_step`/`safe_bind` 而项目里没有这些通用引理 | 退回上一层抽象，从 `safeExec` 规则集里找等价规则 |
| 全局展开 monad 组合子语义 | `unfold bind, seq, choice, test in *.` 把整个程序语义摊开 | 只展开当前要对齐的一层 wrapper / body；其余保留在 safeExec / monad 规则层 |
| assert 引入新的程序相等性子目标 | `assert (... : ... = ...)` 之后 goal 变成含 bind/choice/test/whilebreak 的程序相等式 | 不要用裸相等式重建程序对齐；改用 `safeExec_bind`、choice/test 规则、`whilebreak_unfold` 与 `prog_nf` 推进 |
| **过早 `entailer!` 丢掉范围资源** | 目标是 `... p # Int \|-> x ... \|-- [\| x 的有符号范围 \|] && ... p # Int \|-> x`，却先 `entailer!`/`cancel`，把携带范围的 points-to cancel 掉，目标坍塌成无前提的裸不等式 `x >= -2147483648`（不可证） | **绝不要**判 `match`/`accept_diff`！判 `revise_idea`：先在 entailment 层用 `prop_apply (valid_store_int p); Intros.`（不消耗资源）抽出 `[\|Int.min_signed <= x <= Int.max_signed\|]`，再 `entailer!`，残留常量目标用 `replace Int.min_signed with (-2147483648) in * by reflexivity; lia` 收尾。**不要** `sep_apply store_int_range`（会消耗右侧仍需的 points-to） |
| 函数/命题外延性 | `apply functional_extensionality.` / `apply propositional_extensionality.` | 除非目标本身就是低层语义等价，否则全部禁用 |

**判定责任完全在 judge**：编排器不做这类模式的自动检测，上表任一反模式命中时必须由你给出 `revise_idea`（且 `revised_step` 按 §5 要求写清修正方向），否则错误路线会被 accept 并放大。

## 3. 计划外 Search / 计划失配

step 上的 `search_query` 字段是 idea-plan ↔ prove-agent ↔ idea-judge 三者共享的 schema。判定规则：

- `search_query` 为空 + prove-agent 输出 `Search ... .` / `Check ... .` / `Print ... .`：plan 漏了「先搜索」这一步。给 `revise_idea`，提示在新 step 里把这次实际发出的 query 写进 `search_query`，并把搜索结果作为下一步 expected 输入。
- `search_query` 非空 + prove-agent 的 tactic **等价于**它（去掉空白和大小写后字符串相等）：`accept`。
- `search_query` 非空 + prove-agent 的 tactic **明显不同**（关键词被改、加了多个猜测词、变了命令）：`retry_tactic`，hint 里要求严格按 `search_query` 执行。
- `search_query` 非空 + prove-agent 输出**完全不是**信息查询命令（直接 `apply` / `sep_apply` / 等等）：`retry_tactic`，提示当前 step 是搜索阶段，必须先发 `search_query`。

判定 prove-agent 是否真在做 query，主要看这些命令前缀：`Search `、`SearchPattern `、`SearchAbout `、`Check `、`Print `、`About `、`Locate `。

## 4. 结构性 tactic 警示

下列 tactic 引入新假设 / 子目标，是「难以原地撤销的承诺」。应高警惕：

- `assert (...)` / `assert (... : ...)`
- `pose proof ...`
- `enough (...)`
- `set (... := ...)`

判定规则：

- 这些 tactic 本身**不一定错**。但当上下文里已经有可用的 H（比如已有 `safeExec ... X`），却 `assert` 一个新的同形态 subgoal —— 见 §2 的「凭空 assert safeExec」反模式，强制 `revise_idea`。
- 如果**本步**就是 `assert`，且 sub-proof 失败了 ≥ 2 次：倾向 `revise_idea`，因为继续在错误结构性承诺上挣扎只会浪费预算。orchestrator 在 `max_revise` 用尽时会触发一次性步骤回退。

## 5. revise_idea 时 revised_step 的最低要求

当 verdict = `revise_idea`，必须给出 `revised_step` JSON 至少包含：

- `description`：用一句话说明「为什么原 step 走错了 + 应当怎样走」。
- `expected_tactic`：一行可执行的具体 tactic（或 `Search ...` 命令）。**不要**写多行宏。
- `expected_state_change`：执行后 state 应该变成什么样（program 形态 / hypothesis 形态 / 是否 proof_finished）。
- 如果新 step 是搜索 lemma：**必须**填 `search_query`，与 `expected_tactic` 中的实际 query 一致。
- 如果新 step 是 H-destructuring 链：在 description 里**显式**点出从哪条 H 出发、哪个 wrapper 先 unfold、用 `safeExec_bind` 还是 `safe_choice_*`。

## 6. retry_tactic 时 hint 的最低要求

当 verdict = `retry_tactic`，hint 应当：

- **指出**当前 tactic 的具体毛病（语法 / 方向 / 缺前提 / 关键词）。
- **建议**下一次 tactic 的具体形式（不必要写完整命令，但关键的算子或 lemma 名要明确）。
- **不**要泛泛说「换一种方法试试」。

> 详细 tactic 反例与排查表如需查阅，按需加载：
> `<load_resource skill="vc-refinement-planning" file="refinement-proof-tactics.md"/>` §5「常见失败模式与排查」。
