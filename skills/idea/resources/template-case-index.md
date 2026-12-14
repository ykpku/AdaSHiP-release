# Template-case 索引（先看摘要再决定是否拉全文）

> 这份资源 ~150 行，**远小于**任何一个完整的 `template-cases/*.v`（100-500 行）。
> 拉全文之前，**先看本文件对应那一节**，确认它真的覆盖你目标的 tactic 模式，再决定是否值得花 token 把整份 `.v` 拉进上下文。
>
> 如果摘要里给出的 tactic 序列已经足够你写出 step description，**就不用拉全文**。

---

## 1. `Always_pos_proof_manual.v`（130 行 · 纯算术 / 分类分支）

**域**：单变量二次系数 `a x^2 + b x + c` 的恒正性判定。状态：纯整数。

**predicate / definition 触及**：`Always_pos`、`Z.eq_dec`、`Z_ge_lt_dec`、`Z_gt_le_dec`、`Z.quot_lt_upper_bound`、`Z.quot_le_lower_bound`。

**主要 tactic 模式**：

```coq
pre_process. entailer!. unfold Always_pos.
destruct (Z.eq_dec a_pre 0); try lia.
destruct (Z_ge_lt_dec (b_pre*b_pre - 4*a_pre*c_pre) 0); try nia.
destruct (Z_gt_le_dec a_pre 0); try lia.
(* 必要时 pose proof <quot lemma>; nia. *)
```

**典型示例**：
- `proof_of_Always_positive_simple_return_wit_2`：三层 `destruct ... ; try nia`，关键 `assert (b_pre*b_pre÷4 < a_pre*c_pre). { apply Z.quot_lt_upper_bound; nia. }` 抽局部纯断言。
- `proof_of_Always_positive_return_wit_3/4`：单串 `destruct/try lia/try nia`，无需 `assert`。

**最适合用作模板的目标**：纯条件、分类分支、不可达分支（SKILL.md §6）。

**反向：什么情况下别拉它**：目标里有 `safeExec` / `**` / spatial predicate。这个文件里**没有**安全执行 / 资源谓词的内容。

---

## 2. `bst_fp_delete_proof_manual.v`（307 行 · 二叉搜索树 + 父链 zipper）

**域**：BST 删除最小元 / 删除指定 key。状态：树结构 + 父链 (`store_ptb` 是 path-to-bottom zipper)。

**predicate / definition 触及**：`store_tree`、`store_ptb`、`LH` (path 节点)、`empty`、`store_tree_zero/not_zero/make_tree`、`store_ptb_LH/app/store_tree`、`store_tree_make_tree`。

**主要 tactic 模式**：

```coq
(* 拆出树根 *)
sep_apply (store_tree_not_zero <args>); [ | try tauto .. ].
Intros l0 k v r0 pl. Intros pr.
(* 路径前缀拼接 *)
sep_apply (store_ptb_LH b b_v_2); [ | try tauto .. ].
sep_apply store_ptb_app.
(* 重建树 *)
sep_apply (store_tree_make_tree <args>); [ | try tauto | try tauto].
Intros p_root.
Exists p_root b_v_value b_v_key.
entailer!.
```

**典型示例**：
- `proof_of_replace_min_entail_wit_1`：先 `Exists b_pre_v nil tr`，再 `simpl store_ptb. entailer!.` —— 经典「witness + entailer」。
- `proof_of_Delete_entail_wit_2`：`Exists b_v_left (LH ... :: pt0_2) l0`，路径展开后 `sep_apply store_ptb_LH/store_ptb_app`，然后 `entailer!`。
- `proof_of_replace_min_return_wit_1_1`：从空树 `Exists` 给 `0` witness，串 `sep_apply` + `Intros` + 用 `assert ... |-- ...; sep_apply H17.` 形成局部 view-shift。

**最适合用作模板的目标**：
- 后件以 `EX` 开头给地址/路径/列表 witness（SKILL.md §2）。
- 左右两侧都是树/路径谓词但形态不同（SKILL.md §3：拆 `store_tree_not_zero`、合 `store_tree_make_tree`、追加 `store_ptb_app`）。

**反向：什么情况下别拉它**：目标里有 `safeExec` / `whilebreak` / `bind`。这个文件**没有** monad / refinement 内容。

---

## 3. `dll_queue_proof_manual.v`（108 行 · 双向链表队列）

**域**：双向链表实现的 FIFO queue。状态：链表头尾 + 内部 `dllseg` 段。

**predicate / definition 触及**：`store_queue`、`dllseg`、`dllseg_len1`、`dllseg_dllseg`、`dllseg_head_zero`、`dllseg_head_neq` / `dllseg_head_neq_destruct_tail`。

**主要 tactic 模式**：

```coq
pre_process. subst.
unfold store_queue.
Exists q_head retval.
sep_apply dllseg_len1; [ | tauto ].
sep_apply (dllseg_dllseg q_head).
entailer!.
```

或针对 head/tail 分支：
```coq
sep_apply dllseg_head_neq_destruct_tail; [ | tauto ].
Intros z l0 a.
Exists z 0 l0 a.
entailer!.
```

**典型示例**：
- `proof_of_enqueue_return_wit_1_1` / `_1_2`：`unfold store_queue → Exists head/tail → 多段 sep_apply → entailer!`。
- `proof_of_dequeue_which_implies_wit_1`：`unfold store_queue. Intros h t. simpl. Intros h_next. Exists h_next t 0 h.` —— 把 `dllseg` 头 `simpl` 一层拆出 `h_next`，再给 witness。

**最适合用作模板的目标**：纯 spatial 资源拆合（SKILL.md §3），尤其是 `dllseg` 这类带头尾指针的链表片段 split / merge / cons / tail。

**反向：什么情况下别拉它**：目标涉及树 / 数组索引 / `safeExec` / 抽象状态。这个文件只演示**链表**资源 view-shift。

---

## 4. `exgcd_proof_manual.v`（345 行 · 扩展欧几里得 + 辅助 lemma）

**域**：扩展 GCD `(x, y)` such that `a*x + b*y = gcd(a, b)`。状态：纯整数 + 多重证明分支。

**predicate / definition 触及**：`Z.gcd`、`Zabs`、`Z.quot`、`Z.rem`、`Z.gcd_rem`、`exgcd_reduction'/exgcd_reduction`（自定义 lemma）、`Z_gcd_divide_l/r`、`Z_abs_quot_rem`。

**主要 tactic 模式**：

```coq
(* 选 disjunction 分支 *)
Right. (* 或 Left. Left. / Left. Right. *)
Exists (x_pre_v_4 - a_pre ÷ b_pre * y_pre_v_4) y_pre_v_4.
(* 化简 GCD *)
rewrite Z.gcd_comm. rewrite <- (Z.gcd_rem a_pre b_pre H5). rewrite Z.gcd_comm.
entailer!.
+ apply (exgcd_reduction _ _ _ _ H5 H3 H4).
+ pose proof (Z.quot_rem a_pre b_pre ltac:(lia)). lia.
```

特殊：本文件包含**辅助 lemma 设计**示例（`exgcd_reduction_pre`、`exgcd_reduction'`、`exgcd_reduction`），可作为「确实没有现成 lemma 时如何写新 lemma」的参考。

**典型示例**：
- `proof_of_exgcd_return_wit_1_1/2/3`：`Left. Left.` 选左分支 + `Exists 0 (-1)/0/1` 给 witness + `rewrite Z.gcd_0_r` 化简 + `entailer!`。
- `proof_of_exgcd_return_wit_2_2`：22 行，含 4 个 bullet 的 side condition；展示如何用 `pose proof + apply Z.quot_le_compat_l + nia` 攻整数算术界。
- `proof_of_exgcd_return_wit_2_1`：`Right.` + 一行 `Exists` + `rewrite Z.gcd_comm` 双向 + `apply (exgcd_reduction ...)`。

**最适合用作模板的目标**：
- 后件含 disjunction / 多层 `EX`，需要先选分支再给 witness（SKILL.md §2）。
- 整数算术 + 多重 `destruct` 分支与不可达情况（SKILL.md §6）。
- wand / `Intros_r` 引入右侧资源（虽然本文件 wand 用得少；如需 wand 重型示例改看 §5「wand 转换」对应案例）。

**反向：什么情况下别拉它**：目标里有 spatial 资源 / 链表 / 树 / `safeExec`。这个文件**全是纯算术**。

---

## 5. `int_array_merge_rel_proof_manual.v`（356 行 · 排序合并 + safeExec refinement）

**域**：mergeSort 的 merge 步骤 + 抽象 monad-refinement。状态：两段输入数组 + 输出数组 + monad 抽象状态 `(l1, l2, l3)`。

**predicate / definition 触及**：`store_int_array_rec`、`store_int_array_rec_Zlength` / `_cons` / `_tail_merge`、`replace_Znth`、`Znth0_cons`、`merge_from_mid_rel`、`merge_body`、`whilebreak`、`safeExec`、`prove_by_one_abs_step`、`abs_choice_left|right`、`abs_test_step`、`abs_return_step`、`derivable1_orp_intros1|2`、`safeExec_monad_Atrue_finnal`、`safeExec_return_Atrue_finnal`、`safeExec_bind`。

**主要 tactic 模式**（refinement / safeExec 那一面，**最重要**）：

```coq
(* 1. spatial 那一面 *)
prop_apply (store_int_array_rec_Zlength arr_pre j). Intros.
destruct l2_2; [ rewrite Zlength_nil in H10; lia | ].
sep_apply (store_int_array_rec_cons ret_pre); [ | lia ].
sep_apply (store_int_array_rec_tail_merge arr_pre (q_pre + 1)); [ | lia ].
Exists l6_2 (l5_2 ++ z :: nil) l4_2.
Exists l1_2 l2_2 (l3_2 ++ z :: nil).
entailer!.

(* 2. 抽象状态那一面：在 H 上抽象一步退一步 *)
unfold merge_from_mid_rel in *.
rewrite (whilebreak_unfold _ _) in H2.
prove_by_one_abs_step (inl (l1_2, l2_2, l3_2 ++ z :: nil)).
unfold merge_body. rewrite !Znth0_cons in H.
abs_choice_right.
abs_test_step; [ lia | ].
abs_return_step.
```

**典型示例**：
- `proof_of_merge_entail_wit_2/3`：完整展示「资源 view-shift + safeExec 抽象 step」的混合 VC 证明。
- `proof_of_merge_entail_wit_4/5`：`rewrite <- derivable1_orp_intros1|2` 选 disjunction 后用 `Exists` + `pose proof Zlength_nonneg + lia` 的小技巧。
- `proof_of_mergeSort_derive_low_level_spec_aux_by_low_level_spec`：`safeExec_bind` + wand + `derivable1_wand_sepcon_adjoint` 的高阶 spec 派生。

**最适合用作模板的目标**：
- safeExec bind/choice 分支对齐（SKILL.md §1，主要是 `prove_by_one_abs_step` 风格）。
- 抽象状态 witness 与状态关系构造（SKILL.md §4，特别是 `inl ... / inr ...` choice 分支）。
- 数组结构资源拆合 / cons / tail_merge（SKILL.md §3）。
- derive_low_level_spec_aux + wand（SKILL.md §5）。

**反向：什么情况下别拉它**：纯算术 / 链表 / 树。即使是数组目标，如果不涉及 `safeExec` 抽象，也不必拉它（文件本身偏重 monad refinement）。

---

## 6. `monadbasic.v`（523 行 · monad / program / while 定义参考）

**域**：`MonadLib/monadnrm` 的 monad / program 抽象层基础定义。**这是参考资料，不是 manual proof**。

**主要 section**：
- `Section stmonad`：`M`、`ret`、`rbind`、`getst`、`program`、`bind`、`seq`、`choice`、`test`、`put`、`Coercion M_to_program / step_to_program`。
- `Section mono_and_continuous_lemmas`：mono / continuous 性质（高级，多数 VC 用不到）。
- `Section while_monad`：`while`、`whileret`、`whilebreak` 定义 + `while_unfold` / `whileret_unfold` / `whilebreak_unfold` 展开 lemma + `prog_nf` 实现。
- `Section monad_equiv_lemmas`：`bind_assoc`、`bind_choice_equiv`、`bind_seq_equiv`、`bind_bind_equiv`、`prog_nf_in` ltac。
- `Section Program_trans`：跨 program transformer / `safeExec_proequiv` 形式化基础。
- `Definition ATrue`：常用的 trivial precondition。

**何时拉**：
- 当你不确定某个 monad 组合子（`bind` / `choice` / `test` / `seq` / `whilebreak`）的精确签名时。
- 当 `prog_nf` / `prog_nf in H` / `bind_bind_equiv` 等 tactic 需要核对它**到底能化简哪些形态**时。
- 当你怀疑某个 `_unfold` lemma 是否存在时（`while_unfold` / `whileret_unfold` / `whilebreak_unfold`）。

**何时别拉**：当你只是写 manual proof 步骤而不查抽象签名时。**它本身没有任何 manual proof 示例**。

---

## 7. `safeexec_lib.v`（316 行 · safeExec 规则与 tactic 实现参考）

**域**：`safeExec` 抽象层的所有规则。**这是参考资料，不是 manual proof**。

**主要内容**：
- `Definition safe`、`Definition safeExec` —— **不要 unfold**（参见 `refinement-proof-tactics.md §1.4 / §5.9`）。
- `Definition hs_eval`、Notation `P -@ s -⥅ P' ♯ a`、`P -@ s -→ P'`。
- `Section safeexec_rules`：本项目所有 safeExec 抽象层规则的集中地：
  - `safeExec_bind`（消去方向：`safeExec P (bind c k) X → exists X', safeExec P c X' /\ ∀ a, safeExec ... (k a) X`）
  - `safeExec_choice_l/r`、`safeExec_test`、`safeExec_test_bind`
  - `safeExec_return_Atrue_finnal`、`safeExec_monad_Atrue_finnal`
  - `safe_step` / `safe_choice_l|r` 的 ltac 实现
  - `prove_by_one_abs_step` 的 ltac 与配套 `abs_*` (`abs_choice_left|right`、`abs_test_step`、`abs_return_step`、`hsevalchoice_left|right_derive`、`highret_eval2`、`highstependret_derive`)
  - `program_para_equiv`、`safeExec_proequiv`（program equivalence 收尾）

**何时拉**：
- 当你要写 H-destructuring 链（§1 模板的核心打法），但不确定某个 `safe_*` 或 `safeExec_*` 引理是否存在 / 它的 statement 方向是什么。
- 当 prove-agent 报「Cannot find the head pattern of `safe_choice_l/r`」之类的错时，这里能确认它是否真的需要 `prog_nf in H` 在前。
- 当你判断「必须新增辅助 lemma」之前，应当先在这里确认**没有**已有规则可用。

**何时别拉**：当你只是判定模板分类或写 step description 而不需要查规则签名时。`refinement-proof-tactics.md §3` 已经把最常用规则的签名摘出来了，先看它，**再**决定是否拉本文件。

---

## 加载优先级建议

**第一轮**（识别目标模板时）：只看本索引 + `planning-templates.md` 对应小节。**不要**拉任何 `.v`。

**第二轮**（写出第一版 step list 后，发现不确定具体 tactic 名字 / 签名）：拉 `refinement-proof-tactics.md` 一份。

**第三轮**（仍然不够，或者目标特别像某个 manual case）：根据本索引选择**一份** `.v` 拉全文。**不要**同一轮拉多份 `.v`。

**最后兜底**（怀疑某个抽象层规则不存在 / 签名不清）：拉 `safeexec_lib.v` 或 `monadbasic.v` 之一。仍然**只拉一份**。
