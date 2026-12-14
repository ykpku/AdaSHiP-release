# 缺 lemma 时的 idea-agent 决策策略

> 这份资源**只在需要时按需加载**（`<load_resource skill="vc-refinement-planning" file="lemma-search-policy.md"/>`）。
> always-on 的 SKILL.md 只保留 5 步精要骨架；当一个 step 已经触发 `retry_tactic` ≥ 1 次、或者
> idea-plan 在规划阶段就判断「这一步必须靠 Search 才能写出 expected_tactic」时，
> 才把这份文件拉进上下文。

---

idea-agent **不直接搜索 lemma**，也不应该让 prove-agent 盲猜 lemma 名。下面是当 prove-agent
反复尝试失败、或目标需要 split / merge / rewrite / apply 但上下文没有合适假设时的
完整决策流程。

## 1. 先判断是否真的需要 lemma

优先让 prove-agent 先尝试低成本 tactic：

- 自动化 tactic：`entailer!` / `assumption.` / `easy.` / `tauto.` / `auto.` / `eauto.` / `int_auto.` / `lia.` / `nia.` / `congruence.` / `discriminate.` / `reflexivity.`
- 简化条件或者命题：`subst` / `simpl` / `unfold` 目标中的 predicate / function

如果这些无法简化目标形态，才进入 lemma 搜索。

## 2. 规划搜索顺序

把当前步骤修订为「搜索并验证候选 lemma」，并在 `expected_tactic` 中提示 prove-agent 优先输出 `Search ...` 或尝试已知候选。**强烈建议同步在 step 上填写 `search_query` 字段**（参见
《`search_query` 字段语义》一节），这样 judge 可以直接对照 prove-agent 的输出是否照计划执行。

1. 从当前 goal 提取**一个最稳定关键词**：通常是左侧/右侧 predicate 名或已知 lemma 名前缀，例如 `store_char_array`。不要把 predicate、目标后件、`Znth`、`split` 等多个猜测同时塞进第一条 Search。
2. 若结果太多，再加一个操作词：`split`、`merge`、`tail`、`length`、`Zlength`、`Znth`、`firstn`、`skipn`。
3. 若查询报错或无结果，下一步应**减少约束或换短关键词**，例如从 `store_char_array_missing_i_rec store_array` 缩成 `store_char_array` 或 `missing_i`，而不是继续补更多词。
4. 一轮只规划一条 `Search` / `Check` / `Print`，等待 query 结果回来后再判断。
5. 先查当前 proof / goal header 已 import 的 `lib/<module>.v` 对应模块。
6. 再查所有 `lib/*.v` 中同类 predicate / function。
7. 再查其它 `VC/**/*_proof_manual.v` 中类似 `sep_apply`、`rewrite`、`assert` 用法。
8. 找到候选后必须验证：签名匹配、前提可证、方向正确、参数能实例化。

**坏例子**：`Search store_char_array store_char_array_missing_i_rec Znth.`
这种过窄查询很容易把正确 lemma 排除掉。

**好例子**：先 `Search store_char_array.`，如果结果太多再 `Search store_char_array split.`。

## 3. 找到候选 lemma 后如何判断

- 候选是 `P |-- Q`，而当前前件中有 `P`：让 prove-agent 试 `sep_apply lemma_name`。
- 候选方向相反：让 prove-agent 搜 `_rev` / `_merge` / `_split` 变体，或改成 `rewrite <- lemma`。
- 候选有前提：规划下一步先证明前提。
- 候选需要参数：hint 里明确参数来自当前 goal 的哪些变量。
- 如果 query 结果已经包含候选名，必须优先使用 query 返回的真实候选；不要继续使用未在 query 结果中出现过的猜测 lemma 名。

## 4. 确实没有现成 lemma 时

只有在搜索已导入 lib、全局 lib、历史 proof_manual 都失败后，才规划新增辅助 lemma。
idea-agent 应输出一个**可维护的 lemma 设计**，而不是让 prove-agent 在主证明里硬凑。

新 lemma 设计应包含：

- `name`: 按用途命名，如 `<predicate>_split`、`<predicate>_merge`、`<from>_to_<to>`、`<predicate>_<operation>`。
- `location`: 优先放到定义该 predicate 的 `lib/<domain>.v`。
- `statement`: 写清 `forall` 参数、纯前提、`left_side |-- right_side` 或等式。
- `purpose`: 说明服务哪个 `proof_of_*_wit_*`，做 split / merge / pure extraction / list arithmetic / map update 中哪一种转换。

如果当前任务不允许编辑 lib，idea-agent 应给出 `revise_idea`，提示需要用户或上层工具补充辅助 lemma，而不是继续要求 prove-agent 重试同一 tactic。

## 5. 无法证明辅助 lemma 时的记录要求

如果辅助 lemma 本身也卡住，idea-agent 应要求记录：

- 搜索过哪些文件 / 模块；
- 用过哪些关键词和 `Search` 命令；
- 为什么候选 lemma 不适用；
- 新 lemma 放在哪里、名字是什么、还缺什么证明。

主证明不要无说明地留下 `Admitted`。

---

## `search_query` 字段语义（idea-plan ↔ prove ↔ judge 共享 schema）

为了让搜索计划、prove-agent 实际执行、judge 校验三段对齐，`ProofStep` 上有一个
**可选的** `search_query` 字段。它的约定是：

- **由 idea-plan 填写**：当当前 step 的 `expected_tactic` 主要是「先做 Search/Check/Print 信息查询」时，
  把准备让 prove-agent 发出的查询命令（精确到字符串）放到 `search_query`。例如：
  - `search_query: "Search store_char_array."`
  - `search_query: "Search store_char_array split."`
  - `search_query: "Check safeExec_bind."`
- **由 prove-agent 在 tactic 输出中执行**：直接把 `search_query` 的内容作为信息查询命令提交（项目里这类命令已被 `prove_agent` 视为「query 一轮」，不会消耗 retry 预算）。
- **由 idea-judge 校验**：判定 prove-agent 是否照 `search_query` 执行：
  - 如果 prove-agent 输出了**计划外**的 `Search`/`Check`/`Print`（即 `search_query` 为空但 prove-agent 主动发起 query），judge 应当倾向 `revise_idea`，而不是 `retry_tactic` —— 这通常意味着 plan 漏了一步「先搜索」。
  - 如果 prove-agent 输出的 query 与 `search_query` 不匹配（关键字明显不同 / 加了多个猜测词），judge 应给出 `retry_tactic` 并在 hint 里指出应当严格执行 plan 给定的 `search_query`。
  - 如果 `search_query` 为空且 prove-agent 也没发起 query，正常按 verdict 判定。

`search_query` 不是必填项；只在「这一步是搜索 lemma」时才填。普通推理 step 留空即可。

填写示例（idea-plan JSON 输出片段）：

```json
{
  "index": 4,
  "description": "在 lib 中搜索能把 store_char_array 拆出索引 i 的 lemma",
  "expected_tactic": "Search store_char_array.",
  "search_query": "Search store_char_array.",
  "expected_state_change": "得到候选 lemma 名（如 store_char_array_split），下一步用 sep_apply 验证"
}
```

如果第一轮搜索结果太多，下一步的 step 应当是：

```json
{
  "index": 5,
  "description": "在上一步结果太多时，加一个操作词 split 缩小搜索范围",
  "expected_tactic": "Search store_char_array split.",
  "search_query": "Search store_char_array split.",
  "expected_state_change": "在结果列表里找到 *_split 形态的候选，下一步选择最匹配 goal 形态的一个"
}
```
