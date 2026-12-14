# idea-plan 注意点：六大目标结构模板

> 这份资源**只在需要时按需加载**（`<load_resource skill="vc-refinement-planning" file="planning-templates.md"/>`）。
> always-on 的 SKILL.md 只保留「核心规划纪律」与「模板分类索引」；
> 当你识别出当前目标属于下面 6 大模板中的某一种，**才**把这份文件拉进上下文。
>
> 顺序约定：先按 SKILL.md 的「模板分类索引」找到对应小节，**只读你需要的那一节**；
> 不要把 6 个模板全部展开后逐条比对。

---

## 1. safeExec bind / choice 分支对齐

当 proof state 中有 `safeExec P (bind c k) X`、`safeExec P (choice c1 c2) X`、`safeExec P (test ...) X`，或者前件中的执行语义需要和后件执行语义对齐时，建议拆成：

1. 执行项目预处理，并观察 `safeExec` hypothesis 的程序形态和目标程序形态，根据定义的 monad 抽象程序形态，规划证明步骤。
2. 若仍处在 entailment/EX 层（右侧是 `[| safeExec ... |] && spatial`），先选择 witness
   并 `entailer!.` 暴露纯 `safeExec` 目标；不要在这之前改造已有 H。
3. **优先在已有 `safeExec` hypothesis 上反向消去**：对 `bind` 用 `eapply safeExec_bind in H as (X' & ? & H_cont)`，对 `choice` 用 `safe_choice_l H` / `safe_choice_r H`，对 `test` 用 `safeExec_test_bind` / `safe_step`，对 `whilebreak` 只展开一层再 `prog_nf in H`。**不要** `assert (Hbind : safeExec ...)` 重新构造一个新的 safeExec 子目标。
4. 只展开当前需要对齐的一层抽象程序或测试条件；不要把整个程序降到逐点关系语义。
5. 根据 guard、返回值等纯事实选择 `safe_choice_l` / `safe_choice_r` 或测试分支。
6. 若分支直接得到目标 continuation，规划 `apply (H_cont ...) in H`、`exact`、或 `specialize ... with (P' := ...)`。
7. 若分支产生新的抽象状态，转入「抽象状态 witness 与状态关系构造」模板。
8. 收尾路线（最常见）：在 H 与目标程序对齐到 syntactic-only 差距后，`revert H; apply safeExec_proequiv; prog_nf`；如果 `prog_nf` 不够再补 `rewrite bind_bind_equiv`。
9. 若卡住，加载基础库参考定义和 lemma：
   - `<load_resource skill="vc-refinement-planning" file="template-cases/monadbasic.v"/>`
   - `<load_resource skill="vc-refinement-planning" file="template-cases/safeexec_lib.v"/>`

参考完整证明案例（用 `safeExec_bind` / `prove_by_one_abs_step` / `abs_choice_left|right` / `abs_test_step` / `safe_choice_l|r` / `whilebreak_unfold` + `prog_nf` 等对齐 bind/choice/test 分支）：
- `<load_resource skill="vc-refinement-planning" file="template-cases/int_array_merge_rel_proof_manual.v"/>`

详细 tactic 表与反例参见 `<load_resource skill="vc-refinement-planning" file="refinement-proof-tactics.md"/>` §1.4 / §3 / §4.2.b。

---

## 2. 存在 witness 与后件形态构造

当后件以 `EX`、返回值 disjunction、抽象后置状态、或者「某个结构更新后的谓词」开头时，证明的关键通常是先选择正确 witness，建议拆成：

1. 预处理后先读后件，明确每个 `Exists` 对应的是返回值、地址、列表片段、状态还是 continuation。
2. 优先选择与上下文已有变量、等式、已更新状态最接近的 witness。
3. 如果目标是左右分支，先根据纯事实选择 `Left` / `Right`，再给 witness。
4. 给完 witness 后用 `entailer!` 暴露剩余关键差异。
5. 如果剩余目标是资源差异，转入「结构化资源拆合与回填」模板。
6. 如果剩余目标是执行语义或状态关系，转入 `safeExec` 或「抽象状态 witness 与状态关系构造」模板。

参考完整证明案例（`Exists ...` 给地址、列表片段、状态、`Some/None` witness；`Left` / `Right` 选择 disjunction 分支）：
- `<load_resource skill="vc-refinement-planning" file="template-cases/bst_fp_delete_proof_manual.v"/>`
- `<load_resource skill="vc-refinement-planning" file="template-cases/exgcd_proof_manual.v"/>`

---

## 3. 结构化资源拆合与回填

当左侧和右侧都是同一种结构化资源谓词，但元素、片段、缺失项、更新项或顺序不同，例如 `store_*`、`*_seg`、`*_map`、`iter_sepcon`、数组/链表/表结构谓词时，建议拆成：

1. 先判断当前资源变换是「拆出一个元素/片段」、「合并两个片段」、「删除/插入一项」还是「更新某一项后回填」。
2. 保持资源谓词的抽象层级，优先寻找 split/merge/exclude/equiv/update 类高层 lemma，不要急于展开到底层递归定义。
3. 若需要拆出元素，先规划证明 key/index/membership/NoDup/range 等纯条件。
4. 若需要回填更新后的结构，先规划证明非目标位置保持等价，再应用 missing/equiv/update 类 lemma。
5. 对 list/map/array 形状差异，先用 `map_app`、`app_assoc`、`Znth`/range 等纯重写对齐索引与顺序。
6. 资源结构对齐后再规划 `sep_apply` / `cancel` / `entailer!`。
7. 若一个资源 lemma 需要复杂 side condition，把 side condition 拆成单独证明步骤。

### 3.a C struct / global field points-to 的记号差异

如果左右空间资源看起来只差：

- `&( &( "g") # "Struct" ->ₛ "field")` vs `&( &( "g") ->ₛ "field")`；
- `arch_init_timer.(freqNum)` vs 已展开的具体常量；
- `1000000 / 100` vs `1000000 ÷ 100` 这类具体算式；

不要规划手写 `change` / `replace` 字段地址子项。字段访问记号两侧可能处在
`rvalue_expr` 与 `addr` 两个不同语法层，硬改会报 “expected addr” 类错误。
正确路线通常是回到项目化简 tactic：

```coq
unfold storeArchTick, arch_init_timer.
csimpl.
simpl.
entailer!.
```

对 `OsTickTimerInit_return_wit_*` 这一类 RETURN VC，manual proof 的稳定骨架是
`pre_process; entailer!; unfold tick_init_tset; destruct ...; unfold storeArchTick, arch_init_timer; csimpl; simpl; entailer!`。
规划时应优先保持这个整体顺序，而不是在 `entailer!` 部分取消后对残留字段地址做局部手术。

参考完整证明案例（树/链表/数组的 split / merge / make / divide / cons / tail_merge / sllbseg_sllbseg 等高层 lemma 拆合与回填）：
- `<load_resource skill="vc-refinement-planning" file="template-cases/bst_fp_delete_proof_manual.v"/>`
- `<load_resource skill="vc-refinement-planning" file="template-cases/dll_queue_proof_manual.v"/>`
- `<load_resource skill="vc-refinement-planning" file="template-cases/int_array_merge_rel_proof_manual.v"/>`

---

## 4. 抽象状态 witness 与状态关系构造

当目标要求证明某个抽象状态更新、状态迁移关系、或 `LastSeen`/postcondition 中的状态一致性时，建议拆成：

1. 先识别被更新的是哪个抽象状态字段、局部组件或全局状态片段。
2. 构造完整的新状态 witness，而不是只规划局部字段更新。
3. 展开必要的 `replace_*` / `update_*` / record field，保持无关字段不展开。
4. 若目标包含状态迁移关系，规划构造 reflexive/transitive relation 或对应一步 transition。
5. 若目标包含 `LastSeen`，规划展开 `LastSeen` 后给出旧状态、新状态与关系证明。
6. 对字段等式使用已有 rewrite、`destruct` record、`simpl`、`reflexivity`；对不变量变化转入「结构化资源拆合与回填」模板。

参考完整证明案例（`prove_by_one_abs_step ...`、`abs_choice_*`、`highstependret_derive`、`safeExec_return_Atrue_finnal` 构造新抽象状态 witness 与状态关系）：
- `<load_resource skill="vc-refinement-planning" file="template-cases/int_array_merge_rel_proof_manual.v"/>`

---

## 5. wand / higher-order entailment 转换

当后件含 `-*`、`ALL`、高阶 postcondition、或需要把「给定任意返回值/资源后成立」转成普通 entailment 时，建议拆成：

1. 预处理后先判断目标是否应先引入 universally quantified value 或右侧资源。
2. 对 `ALL` / 右侧变量，规划 `Intros_r` 或相应引入步骤。
3. 对 wand，优先规划 `rewrite <- derivable1_wand_sepcon_adjoint.` 把目标转成普通空间 entailment。
4. 引入 wand 前提资源后，用结构化资源模板完成拆合或 `cancel`。
5. 最后用 `entailer!` 或纯命题 tactic 收尾。

参考完整证明案例（`apply derivable1_wand_sepcon_adjoint` / `rewrite <- derivable1_wand_sepcon_adjoint`、`Intros ret`、derive_high/low_level_spec 系列把 wand/`ALL` 转成普通 entailment）：
- `<load_resource skill="vc-refinement-planning" file="template-cases/exgcd_proof_manual.v"/>`

---

## 6. 纯条件、分类分支与不可达分支

当主要剩余目标是整数界、布尔 guard、位运算、分类析取、互斥条件、`False` 或 constructor 分支时，建议拆成：

1. 先把相关 guard、分类函数、状态标志或比较表达式展开到当前分支需要的层级。
2. 对分类/析取型 hypothesis，先保留原假设，再 `destruct` 分支；不匹配分支用 `lia`、`congruence`、`discriminate`、`tauto` 消掉。
3. 对位运算或复杂算术，不要期望一步 `lia`；先为关键 bit/range 建立局部 `assert`，逐个 rewrite。
4. 对不可达分支，优先寻找上下文中的互斥等式、不等式或 guard 矛盾。
5. 对仍依赖资源的 side condition，先回到资源模板抽取纯事实，再继续纯证明。

参考完整证明案例（多重 `destruct ... eq_dec` / `Z_ge_lt_dec` / `Z_gt_le_dec` 分类，`try lia` / `try nia` / `congruence` 消不可达分支，必要时 `pose proof ... + lia/nia` 建立局部纯断言）：
- `<load_resource skill="vc-refinement-planning" file="template-cases/Always_pos_proof_manual.v"/>`
- `<load_resource skill="vc-refinement-planning" file="template-cases/exgcd_proof_manual.v"/>`

---

## 模板之间的跳转规则

任何一个模板执行到中途若发现剩余目标符合另一个模板，应直接转入：

| 当前模板执行到... | 剩余目标变成 | 应转入 |
|---|---|---|
| 存在 witness 给完后 | 资源差异 | 结构化资源拆合与回填 |
| 存在 witness 给完后 | 执行语义 / 状态关系 | safeExec bind/choice / 抽象状态 |
| 资源拆合中 | side condition 是纯条件 | 纯条件、分类分支与不可达分支 |
| 资源拆合中 | side condition 涉及 safeExec | safeExec bind/choice 分支对齐 |
| safeExec bind/choice 中 | 一步抽象状态前进 | 抽象状态 witness 与状态关系构造 |
| 抽象状态构造中 | 状态字段中嵌入资源 | 结构化资源拆合与回填 |
| wand 转换后 | 资源 entailment | 结构化资源拆合与回填 |

跳转时应在 step description 里**显式记录**「转入 X 模板，因为剩余目标 Y」，方便 judge 阶段对照。
