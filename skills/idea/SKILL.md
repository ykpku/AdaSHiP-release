---
name: vc-refinement-planning
description: idea-agent 专用：为 Rocq 证明目标生成证明路线（plan）。判定/复审证明合规由 vc-refinement-judging skill 负责。
agents: [idea-plan]
when_to_use: |
  当有来自 QCP 符号执行后的 manual VC 存在未证明的 theorem/lemma 等验证条件，
  或者其他需要规划自然语言证明步骤的定理时使用。
priority_base: 10
triggers:
  - type: always
    priority: 20
resources:
  - planning-templates.md
  - lemma-search-policy.md
  - template-case-index.md
  - refinement-proof-tactics.md
  - template-cases/monadbasic.v
  - template-cases/safeexec_lib.v
  - template-cases/bst_fp_delete_proof_manual.v
  - template-cases/int_array_merge_rel_proof_manual.v
  - template-cases/dll_queue_proof_manual.v
  - template-cases/Always_pos_proof_manual.v
  - template-cases/exgcd_proof_manual.v
---

# VC Refinement Planning

这个 skill 是给 **idea-plan** agent 用的。它不负责输出具体 tactic，而是决定证明某定理需要拆成哪些可观察证明步骤或者证明思路。**判定/复审 prove-agent 输出**由配套的 `vc-refinement-judging` skill 负责，不要在这里塞判定规则。

> 本文有意保持精简（始终注入到 prompt）。详细模板与 lemma 搜索策略在按需加载的资源中：
>
> - 6 大目标结构模板的具体规划清单：`<load_resource skill="vc-refinement-planning" file="planning-templates.md"/>`
> - 缺 lemma 时的完整决策流（含 `search_query` 字段语义）：`<load_resource skill="vc-refinement-planning" file="lemma-search-policy.md"/>`
> - 7 个 template-case `.v` 文件的特征摘要（先看摘要决定是否拉全文）：`<load_resource skill="vc-refinement-planning" file="template-case-index.md"/>`
> - 完整 `safeExec` / mixed VC tactic 手册（含 H-destructuring 完整链）：`<load_resource skill="vc-refinement-planning" file="refinement-proof-tactics.md"/>`

## 1. 规划核心纪律（**始终遵守**）

1. **第一步默认必须是项目预处理 tactic**：除非当前 proof state 已经明显处于预处理之后（变量、纯事实、前件/后件都已展开），idea-plan 的第一个 concrete step 必须要求 prove-agent 执行项目已有 skeleton 里的预处理 tactic。如果是 QCP 生成的 manual VC，对 `*strategy*` 证明相关的文件，优先使用 `pre_process_default.`；其它 VC 使用 `pre_process.`。**不能直接从 `Exists`、`Intros` 或展开定义开始。**
2. **确认证明目标类型，生成整个证明思路**：根据不需处理的或者预处理后的 proof state，识别目标中的关键结构特征，按照 §2「模板分类索引」找到对应模板；只在判定模板后才**按需**加载 `planning-templates.md` 对应小节，**不要把 6 个模板全部展开后逐条比对**。证明步骤或思路只跟证明目标内容和状态有关，**严禁照抄注意点作为步骤**。
3. **复杂混合目标优先分治**：有些定理的前提和结论很长，且同时混合 pure、spatial、safeExec、状态关系、分支条件等结构。idea-agent 需要先对齐长前提和长结论中的对应部分，而不是期待一个 lemma 直接解决整个目标。例如 `A && B && C ** D |-- E && F && G ** H` 这类目标，可能需要拆成 `A && C |-- F && H`、`B |-- E`、`D |-- G` 等较小子任务；每个子任务分别用简单证明思路或现有 lemma 完成，整体再通过 `assert (...) { ... }`、新建中间 lemma、`apply`、`rewrite`、`sep_apply`、`entailer!` 等方式回填到原定理。拆分时要保持当前证明的抽象层级：如果已有 entailment、program equivalence、safeExec 保持性或分支执行规则足够表达子任务，**就不要降到逐点语义、函数外延性或手工展开所有组合子的证明路线**。
4. **ENTAIL mixed VC 的固定顺序**：若 `pre_process.` 后已经出现左侧纯事实、空间资源和已有
   `H_exec : safeExec ... X`，而右侧仍是 `EX ...` / `[| safeExec ... |] && spatial`，
   必须先规划 `Exists ...` 选择 witness，再 `entailer!.` 暴露纯 safeExec 子目标；
   **不要**在 `Exists` / `entailer!` 之前 rename、fold/unfold 或 rewrite `H_exec`。
   进入纯 `safeExec` 目标之后，才按 §2.1 的 H-first 规则改造 `H_exec`。
5. **C struct/global 空间资源规范化优先用项目化简**：如果剩余目标只是左右
   points-to 资源中 `&( &( "g") # "Struct" ->ₛ "field")` 与
   `&( &( "g") ->ₛ "field")`、record 常量字段、或具体除法常量的表示差异，
   不要规划手写 `change`/`replace` 字段地址。优先参考同文件 manual proof：
   展开相关 wrapper 和具体 record（如 `unfold storeArchTick, arch_init_timer`），
   再 `csimpl.` / `simpl.` / `entailer!.`。字段地址的 `# "Struct"` 标注通常是
   C 表达式层记号差异，手写改子项容易触发 `rvalue_expr` vs `addr` 类型错误。

## 2. 模板分类索引

下表把当前最常出现的 6 类目标特征映射到 `planning-templates.md` 中的对应小节。**先看 proof state 选模板，再去 resource 里读对应那一节**。

| 目标特征（可单选或并存） | 模板 | 资源 |
|---|---|---|
| `safeExec P (bind / choice / test / whilebreak ...) X`，前后件 safeExec 形态需要对齐 | §1 safeExec bind / choice 分支对齐（含 H-destructuring 优先原则） | `planning-templates.md §1` |
| 后件以 `EX`、`Some/None`、`Left/Right`、抽象后置状态开头，需要先选 witness | §2 存在 witness 与后件形态构造 | `planning-templates.md §2` |
| 左右两侧都是 `store_*` / `*_seg` / `*_map` / `iter_sepcon` / 数组链表谓词，但片段或元素不同 | §3 结构化资源拆合与回填 | `planning-templates.md §3` |
| C struct/global points-to 只差 record 展开、字段地址标注、具体常量表达式 | §3 结构化资源拆合与回填（优先 `unfold concrete_record; csimpl; simpl; entailer!`） | `planning-templates.md §3` |
| 目标含抽象状态更新、状态迁移关系、`LastSeen`、postcondition 状态一致性 | §4 抽象状态 witness 与状态关系构造 | `planning-templates.md §4` |
| 后件含 `-*`、`ALL`、高阶 postcondition、derive_high/low_level_spec | §5 wand / higher-order entailment 转换 | `planning-templates.md §5` |
| 主要剩余目标是整数界、布尔 guard、位运算、分类析取、互斥/不可达分支 | §6 纯条件、分类分支与不可达分支 | `planning-templates.md §6` |

模板**不互斥**：一个 step 完成后剩余目标可能落入另一个模板，规则参见 `planning-templates.md` 末尾的「模板之间的跳转规则」表。

### 2.0 VC 定理名后缀速查

QCP 生成的 VC 定理名后缀直接标识了 VC 类型，可在看到 proof state 之前先给出初始攻击路线（仍以预处理后的真实 state 为准选模板）：

| 名字含 | VC 类型 | 初始攻击路线 |
|---|---|---|
| `_pure` | PURE | 先试 `pre_process. entailer!. lia.`；不行再 `int_auto` / `Z.mod_small`。对应模板 §6 |
| `_safety_wit` | SAFETY | 几乎总是 `pre_process. entailer!. lia.` 关闭。对应模板 §6 |
| `_partial_solve_wit` | PARTIAL_SOLVE | 通常 `pre_process. entailer!.` 即可；不行先 `unfold` 相关谓词。对应模板 §3 |
| `_which_implies_wit` | WHICH_IMPLIES | 谓词变换：unfold 两侧，从 lib 中 `sep_apply` split/merge 引理；目标含 `-*` 用 `derivable1_wand_sepcon_adjoint`。对应模板 §3 / §5 |
| `_entail_wit` | ENTAIL | `pre_process` + `Intros` 后，RHS 每个 ∃ 给一个 `Exists`，再 `entailer!`；**Exists 个数不匹配是头号失败**。对应模板 §2（含 safeExec 时先看 §1 与 §2.1） |
| `_return_wit` | RETURN | 常需先 `Left.` / `Right.` 选析取分支再 `Exists`。对应模板 §2 / §6 |

后缀不在上表时按 §2 的目标特征直接选模板。

### 2.1 safeExec 目标的强制 H-first 规则

如果当前 proof state 同时出现：

- goal: `|- safeExec P G X`，尤其 `G` 形如 `x <- atomic_xxx;; k x`；
- context: `H_exec : safeExec P H_prog X`，同一个 `P`/`X`，且 `H_prog` 是某个 wrapper
  （例如 `Udelay_whilebreak_after ... retval`）；

那么 **进入纯 safeExec 目标后的第一批 step 必须先改造 `H_exec`**，不要先搜索
`atomic_xxx safeExec`，也不要直接 `revert H_exec; apply safeExec_proequiv`。
如果当前还处在 entailment/EX 层，先回到 §1.4 完成 `Exists` + `entailer!.`。
标准规划骨架是：

1. `unfold Wrapper in H_exec.`
2. `eapply safeExec_bind in H_exec as (X' & ? & H_cont).`
3. `safe_choice_l H_exec` / `safe_choice_r H_exec`（由当前 pure guard 决定）。
4. `apply (H_cont (LastSeen ...) (inl ...)) in H_exec.` 或对应 `inr`。
5. 对 `H_exec` 继续 `unfold inner_wrapper` / `rewrite (whilebreak_unfold _ _) in H_exec` /
   `unfold body in H_exec at 1`。
6. 目标侧只展开到同一层后，才允许 `revert H_exec; apply safeExec_proequiv`;
   最后 `rewrite bind_bind_equiv; reflexivity.` 或 `prog_nf.`

`safeExec_proequiv` 是这条链的**收尾**。如果 H 还没有经过 `safeExec_bind in H` /
`safe_choice_* H` / continuation application，直接把 goal 降成 `==` 程序等价通常会把小目标
放大成 `choice/test/atomic/bind` 巨型等价证明。


注意：变量名可不同，但顺序不能变成“先 fold/rewrite H_exec 回 wrapper、搜索 atomic_cycleget、
再 `Exists; entailer!; revert H_exec; apply safeExec_proequiv`”。这正是会把证明带进
大规模程序关系语义的错误路线。

## 3. 缺 lemma 时的处理（精要）

完整决策树在 `<load_resource skill="vc-refinement-planning" file="lemma-search-policy.md"/>`。这里只列**始终适用的 5 步骨架**：

1. 先尝试 0 成本自动化：`entailer!` / `lia` / `nia` / `congruence` / `discriminate` / `tauto` / `auto` / `eauto` / `subst` / `simpl`。简化失败才进入搜索。
2. 一轮 step 只规划**一条** `Search` / `Check` / `Print`，关键词从「最稳定的 predicate 名前缀」开始；结果太多再加一个操作词；无结果就**减词换短**。同步把这条命令字符串填入 step 的 `search_query` 字段（schema 详见 `lemma-search-policy.md`）。
3. 找到候选后**必须验证**：签名匹配、前提可证、方向正确、参数能实例化。没在 query 结果里出现过的 lemma 名**不允许**当作候选。
4. 真没有现成 lemma 才规划新增辅助 lemma，并给出 `name / location / statement / purpose` 四元组。如果当前任务不允许编辑 lib，应直接 `revise_idea`，**不要**让 prove-agent 重试同一无解 tactic。
5. 辅助 lemma 也卡住时必须记录搜索轨迹与 lemma 设计文档，**主证明禁止无说明 `Admitted`**。

## 4. 资源加载策略（节省 token）

- 默认情况：本 SKILL.md 是 always-on，资源**不**自动注入。
- 选定模板后再加载对应资源，按下面优先级，避免「全量拉满」：
  1. **先看 `template-case-index.md`**（每个案例 ~100 行摘要），决定是否需要全量 `.v`；
  2. 如果摘要已经够，**不要**继续拉 `.v`；
  3. 同一轮**最多**拉一份 `planning-templates.md` 的相关章节 + 一份模板对应的 `.v` 案例摘要 / 全文，不要把多份 `.v` 案例全部拉到上下文（300-500 行起步，会迅速吃光预算）；
  4. `monadbasic.v` 与 `safeexec_lib.v` 是 monad 抽象层的**理论参考**，只在判断「程序形态/规则签名不清」时才拉。
- 当 prove-agent 的失败信息里出现 `Search` / `Check` 关键字、或者 idea-judge 已经判定需要搜索 lemma 时，再拉 `lemma-search-policy.md`。
