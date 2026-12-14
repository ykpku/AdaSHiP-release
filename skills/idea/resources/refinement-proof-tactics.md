# Tutorial: 用 `safeExec P prog X` 证明 refinement / mixed VC

本文给出本项目验证脚本中实际可用的全部 tactic 与 lemma，以及 mixed (`spatial + safeExec`)
VC 的标准证明骨架。所有 tactic / lemma 都在
`SeparationLogic/MonadLib/monadnrm/` 与
`SeparationLogic/SeparationLogic/CommonAssertion.v` 中验证存在。

---

## 1. MANDATORY proof workflow — read this first

每个 refinement / mixed VC 的证明都应当按下面的骨架展开。**不要**直接跳进 `safeExec`
hypothesis，先把空间侧理顺。

### 1.1 通用骨架

```coq
pre_process.                (* 项目预处理：strategy 文件用 pre_process_default. *)
(* 1. 选择 witness（先看后件 EX/Left/Right/Some/None） *)
Exists ... .
(* 必要时 simpl 展开 sll/sllseg 之类的 spatial predicate 一层 *)
simpl sll.
(* 2. 用 entailer!. 把 pure 与 spatial 拆开 *)
entailer!.
(* 3. 如果 entailer! 之后剩 spatial side / 抽象状态 side，用 bullets `+` / `-` 分别处理 *)
+ (* spatial 子目标：sep_apply ... ; entailer!. 等 *)
  sep_apply (some_split_lemma ...); [ | side_condition .. ].
  entailer!.
+ (* 抽象状态 / safeExec 子目标 *)
  ...
```

`entailer!` 已经包含 `asrt_simpl`、`andp_cancel`、`simpl_entail`，
会把 `[| P |] && Q` 中的 pure 抽出做成新的 hypothesis 或子目标，并尝试 `cancel`。
所以 pure / spatial 的拆分由 `entailer!.` 完成，不需要独立的拆分 tactic。

### 1.2 关键纪律

1. **第一步必须是 `pre_process.`**（strategy/数组类文件用 `pre_process_default.`）。
   不要从 `Exists` / `Intros` / `unfold` 起手。
2. **先选 witness、再 `entailer!.`、最后才碰 `safeExec` hypothesis。**
   不要在 `entailer!.` 之前 `unfold` 任何 wrapper 进 `safeExec` hypothesis。
3. **每次 `unfold ... in H` 或重写 `while*_unfold` 之后必须 `prog_nf in H`。**
   `safe_choice_l/r H`、`safe_step H` 不会自动帮你做。
4. **wand 处理用 `apply derivable1_wand_sepcon_adjoint`**
   把 `P |-- Q -* R` 转成 `P ** Q |-- R`；
   或者反向 `rewrite <- derivable1_wand_sepcon_adjoint.` 把目标里 `-*` 拆掉再 `Intros ret`。
5. **结束时**：`exact H` 或 `tauto` / `auto` / `lia` / `entailer!.`。

### 1.3 不要这样做

- 不要把执行式同时在目标和假设展开（`unfold X_rel in *`）—— 选一边即可。
  `entail_wit` 类有时确实需要让 hypothesis 与目标都重写到同一层，那时再用 `in *`；
  如果只关心 hypothesis，就只 `unfold X_rel in H`。
- 不要手工“反规约”`bind`/`choice`/`whilebreak`（用 ad-hoc 引理把执行式重新拼起来）——
  优先 `prog_nf in H` + `safe_choice_l/r` + `safe_step`，
  或用 `prove_by_one_abs_step (witness)` + `abs_choice_*` + `abs_test_step` + `abs_return_step`。
- 不要在 mixed VC 中跳过 spatial side 直接攻 `safeExec` hypothesis——
  witness 还没给完前 `safeExec` 子目标的状态形态通常都对不上。

> 注意：`safeExec_bind` 在本项目中是常用 lemma，**允许**通过
> `apply safeExec_bind in H as (X' & ? & ?).` 在
> `derive_high_level_spec_by_low_level_spec` /
> `derive_low_level_spec_aux_by_low_level_spec` 类证明里拆出 continuation。
> 当目标只是要把前件中的执行语义和后件中的执行语义对齐时，优先保持在
> `safeExec` / program equivalence 这一层使用上述规则；不要把证明降到
> 函数外延性、命题外延性或手工展开所有 `bind` / `choice` / `test` 的逐点语义，
> 除非当前 theorem 本身就是这种低层语义等价目标。

### 1.4 「H-destructuring」优先：复用已有 `safeExec` hypothesis

如果上下文里**已经**有一条 `H_exec : safeExec P (...) X`，而目标也是同一个
`X`（甚至同一个 `P`）下的某个 `safeExec ... X`，并且两边的程序在做完若干
`unfold` / `whilebreak_unfold` / bind-associativity 之后能化到同形态——这是
本项目 `*_entail_wit_*` 最常见的形状——那么**首选路线是反向消去 H_exec
直至与目标一致**，而不是用 `assert (Hbind : safeExec ...)` 从零再造一个新的
`safeExec`。理由：

- `safeExec_bind` 的 statement 是 *消去/反演* 方向：
  ```coq
  safeExec P (x : A <- c1;; c2 x) X
    -> exists X', safeExec P c1 X' /\
       (forall P' a, safeExec P' (return a) X' -> safeExec P' (c2 a) X)
  ```
  它的典型用法是 `eapply safeExec_bind in H as (X' & ? & ?)`，**不是**
  `eapply safeExec_bind` 直接拼目标 —— 后者一定 unify 失败。
- 从零再造 `safeExec` 通常意味着要从 atomic 命令的一步执行语义（甚至底层
  `safe σ c X = forall r σ', c σ r σ' -> X r σ'`）开始证；项目里**没有**通用
  的 `safe_step` / `safe_bind` 引理把这条路打通。在 `safeExec` 抽象层之外
  自行展开，几乎一定会卡在不存在的 lemma 上。
- 反过来，从 `H_exec` 出发只需要使用已经存在的 `safeExec_bind` / `safe_choice_l`
  / `safe_choice_r` / `safeExec_test_bind` / `whilebreak_unfold` 这套规则；
  最后再 `revert H_exec; apply safeExec_proequiv` 把目标退回到 `H_exec`，
  剩下的 syntactic 差距用 `prog_nf` 或临时 bind-associativity 引理收尾。

通用骨架：

```coq
(* 0. 进入 safeExec 子目标之前的 pre_process / Exists / entailer! 略 *)

(* 1. 把 H_exec 内部的 wrapper 展开一层，让 bind/choice/whilebreak 暴露出来。 *)
unfold X_wrapper in H_exec.

(* 2. 反向消去最外层 bind（如果是 bind 结构）。 *)
eapply safeExec_bind in H_exec as (X' & ? & ?).
(* 现在 H_exec : safeExec P c1 X'，并新增一个 forall-style continuation 假设 H8. *)

(* 3. 如果 c1 / 其下一层是 choice，按当前已有的 pure 条件挑分支。 *)
safe_choice_r H_exec.        (* 或 safe_choice_l H_exec *)

(* 4. 用 continuation 假设把 H_exec 推到目标侧的 program 形态。 *)
apply (H8 (LastSeen ...) (inl ...)) in H_exec.
(* 或者 apply (H8 ... (inr ...)) in H_exec.；inl/inr 由 choice 的方向决定。 *)

(* 5. 现在 H_exec 的程序与目标程序只差 syntactic 等价，把目标退回 H_exec。 *)
unfold X_wrapper_in_goal.       (* 目标侧也展开同一层 *)
revert H_exec. apply safeExec_proequiv.

(* 6. 收尾：程序等价（通常是 bind-associativity / choice 分配）。 *)
prog_nf.                        (* 项目自动化先试；多半足够 *)
(* 如果 prog_nf 不够，再用一条小辅助 *)
rewrite bind_bind_equiv.
reflexivity.
```

**何时用这条骨架**：目标和 H 都形如 `safeExec _ (something) X`，差距只是
程序变形 + 一次 choice 选择 + 可能的 bind reassoc。绝大多数
`*_entail_wit_*` 中要把 `whilebreak`/`Udelay_whilebreak_*`/`atomic_cycleget`
对齐到目标里的 bind 形态时，都属于这种情形。

**反例（不要这样做）**：

```coq
(* 反例 1：从零 assert，然后试图用 eapply safeExec_bind 拼目标 *)
assert (Hbind : safeExec P (bind c1 c2) X).
{
  eapply safeExec_bind. (* 会失败：safeExec_bind 是消去方向 *)
  ...
}

(* 反例 2：assert 之后展开到底层 safe 关系语义 *)
assert (Hbind : safeExec P (bind c1 c2) X).
{
  unfold safeExec in *.                (* 破坏抽象层 *)
  destruct H_exec as [sigma [HLast Hsafe]].
  exists sigma; split; [exact HLast | ].
  intros r sigma' Hexec.               (* 进入 safe 的逐点关系 *)
  ...                                   (* 然后找不到 safe_step / safe_bind *)
}
```

后者就是把整个证明带进了一条**项目里不通**的小路（没有 `safe_step`、没有
`safe_bind`、`atomic_cycleget` 没有抽象一步执行引理），必然卡死。

---

## 2. Assertion 语法

```
A ::= [| P |]                          (pure proposition)
    | TT                               (true)
    | emp                              (empty heap)
    | e # T |-> v                      (points-to, T 是类型)
    | Pred e1 ... en                   (用户定义 heap predicate, 例如 sll/sllseg/dlistrep/dllseg)
    | A && A                           (logical and)
    | A || A                           (logical or)
    | A ** A                           (separating conjunction)
    | A -* A                           (separating implication, magic wand)
    | EX x: T, A                       (existential)
    | ALL x: T, A                      (universal)
```

Entailment 用 `|--` 表示，记号 `Left` / `Right` / `Split` 分别等价于
`rewrite <- derivable1_orp_intros1` / `rewrite <- derivable1_orp_intros2` /
`apply derivable1_orp_elim`，用于在右侧 disjunction 中选择分支。

---

## 3. `safeExec` 相关 tactic 速查

> 全部限定在 `MonadLib/monadnrm/`：`safeexec_lib.v` 提供 `safeExec` 规则和 tactic，
> `monadbasic.v` 提供 monad 定义、`while` / `whileret` / `whilebreak` 展开 lemma 与 `prog_nf`。

### 3.1 `unfold` —— 标准 Rocq tactic

```
unfold X_rel in H.       (* 只在假设 H 上展开 X_rel *)
unfold X_body at 1 in H. (* 只展开 H 中第一处 X_body *)
unfold X_rel.            (* 在目标里展开 *)
```

通常**先**在 hypothesis 上 unfold 一层 wrapper，再 `prog_nf in H`。

### 3.2 `while*_unfold` —— 展开 `while` / `whileret` / `whilebreak` 一层

```coq
rewrite (while_unfold _ _) in H.
rewrite (whileret_unfold _ _) in H.
rewrite (whilebreak_unfold _ _) in H.
```

按当前程序形态只选择其中一个 unfolding lemma；`entail_wit` 类证明（如 `merge_entail_wit_*`）
里最常见的是：

```coq
rewrite (whilebreak_unfold _ _) in H.
```

### 3.3 `prog_nf` / `prog_nf in H` —— 反复 reassoc bind / 分配 choice / 简化 ret-bind

```coq
Tactic Notation "prog_nf" "in" hyp(H) := prog_nf_in H.
```

`prog_nf` 作用在目标，`prog_nf in H` 作用在假设。任何 `unfold` / `while*_unfold`
之后都建议跟一次 `prog_nf in H`。

### 3.4 `safe_step H` / `safe_choice_l H` / `safe_choice_r H`

```coq
Ltac safe_step H :=
  match type of H with
  | safeExec _ (seq (test _) _) _ => apply safeExec_test in H; [ try safe_step H | auto ]
  end.
Ltac safe_choice_l H := apply safeExec_choice_l in H; try safe_step H.
Ltac safe_choice_r H := apply safeExec_choice_r in H; try safe_step H.
```

注意：这三个 tactic **不会** 自动先 `prog_nf in H`。所以推荐写：

```coq
unfold X_loop in H.
rewrite (whilebreak_unfold _ _) in H.
unfold X_body at 1 in H.
prog_nf in H.
safe_step H.        (* 处理掉 H 头部的 test；剩下若是 choice，再 safe_choice_*。*)
safe_choice_l H.    (* 或 safe_choice_r H *)
```

`safe_choice_l/r H` 会把 `H` 缩成所选分支；`safe_step H` 会把 `test P` 的 `P` 留作侧条件
（一般用 `auto`、`lia`、`tauto` 等纯 tactic 完成）。

常见短路线是只在假设上规约一层并继续沿分支走：

```coq
unfold X_rel in H.
rewrite (whilebreak_unfold _ _) in H.
unfold X_body in H at 1.
rewrite bind_choice_equiv in H.
safe_choice_l H.  (* 或 safe_choice_r H *)
rewrite bind_seq_equiv in H.
apply safeExec_test_bind in H; [ | solve_guard ].
prog_nf in H.
exact H.
```

### 3.5 `prove_by_one_abs_step (witness)` + `abs_*` —— entail_wit 的主流模式

绝大多数 `*_entail_wit_*` / `*_return_wit_*` 的 `safeExec` 子目标，
不是“在 H 上一步步 step”，而是**给一个 witness，让 hypothesis 退一步到目标**：

```coq
Tactic Notation "prove_by_one_abs_step" uconstr(x) := __prove_by_one_abs_step x.
Ltac abs_choice_left  := apply hsevalchoice_left_derive.
Ltac abs_choice_right := apply hsevalchoice_right_derive.
Ltac abs_test_step    := match goal with ... end.   (* 处理 test / bind(test, _) *)
Ltac abs_return_step  := apply highret_eval2.
```

典型骨架（monadnrm `whilebreak` / `choice` 分支对齐模式）：

```coq
+ subst.
  clear - H4 H.
  unfold merge_from_mid_rel in *.
  rewrite (whilebreak_unfold _ _) in H4.
  prove_by_one_abs_step (inl (l1_new, y_data :: l2_new, l3_2 ++ x_data :: nil)).
  unfold merge_body.
  abs_choice_left.        (* 也可能是 abs_choice_right *)
  abs_test_step; [ lia | ].
  abs_return_step.
```

**何时用** `prove_by_one_abs_step` 模式：当 hypothesis 仍是
`safeExec _ (whilebreak body s_old) X`、目标是
`safeExec _ (whilebreak body s_new) X`，并且 `s_new` 是 `body s_old` 跑一步的结果时。

**何时用** `safe_step` / `safe_choice_*` 模式：当 hypothesis 已经被 `whilebreak_unfold` /
`unfold body at 1 in H` 拆到 `bind`/`choice`/`test` 形态，需要在 H 上**沿着分支前进**时。

### 3.6 wand / `ALL` / 高阶 postcondition

```coq
apply derivable1_wand_sepcon_adjoint.  (* 把 P |-- Q -* R 转成 P ** Q |-- R *)
rewrite <- derivable1_wand_sepcon_adjoint.  (* 反向，去掉目标里的 -* *)
Intros ret.       (* 引入 wand/ALL 量化的右侧返回值 *)
Intros_r v.       (* 引入右侧 ALL v, ... *)
```

`derive_high/low_level_spec_*_by_low_level_spec` 类证明中常见组合：

```coq
pre_process.
Exists ... ... .
eapply safeExec_bind in H as (X' & ? & ?).
Exists X'.
entailer!.
apply derivable1_wand_sepcon_adjoint.
Intros l ret.
Exists l ret.
entailer!.
```

并在末尾用 `apply safeExec_monad_Atrue_finnal` / `apply safeExec_return_Atrue_finnal in H`
把 high-level spec 收尾。

### 3.7 `prop_apply` / `sep_apply` / `entailer!` —— spatial side 的常用工具

- `prop_apply (some_lemma_returning_pure_fact ...).` —— 从空间谓词里抽出一个**纯**事实
  作为新 hypothesis（例如 `prop_apply store_int_array_Zlength.` 抽出长度等式），不消耗资源。
- `sep_apply (some_view_shift_lemma ...); [ | side_cond ...].` —— **消耗**左侧的资源
  把它换成 lemma 右侧的形态（split / merge / equiv / divide）。
- `entailer!.` —— 反复化简 pure / and、并尝试 `cancel`，剩下 pure 子目标会以 bullets 留下。
- `cancel.` —— 只做空间消去，不动 pure。
- `Intros` / `Intros x` / `Intros_r v` —— 引入左侧 / 右侧的 EX 与 pure。
- `Exists` / `Exists_l` / `Left` / `Right` / `Split` —— 给 witness、选 disjunction 分支。

---

## 4. Mixed-goal 工作流（spatial + safeExec）

`entail_wit` 类证明的目标通常长这样：

```
H, H0, ... : 已经在 pre_process 后的 pure facts
H_exec    : safeExec ATrue (some_rel ...) X
============================
EX a b ..., spatial_post a b ... ** [| post_pure a b ... |]
            ** safeExec ATrue (some_rel new_state ...) X
```

**推荐顺序**：

1. **选 witness**：`Exists ... .`（包括内部 `simpl sll. Exists ...`）。
2. **`entailer!.`** 把 pure side 推出做子目标 / 新 hypothesis，并尽量 `cancel` spatial。
3. 如果 entailer! 之后剩多个子目标，按 bullets `+` / `-` 分别处理：
   - **spatial 子目标**：`sep_apply (xxx_split ...); [ | tauto].`、再 `entailer!.`。
   - **safeExec 子目标**：先 `subst.` / `clear - H_exec H_pure.`，再选下面任一模式：
     - **prove_by_one_abs_step 模式**（推荐，用于状态前进一步）；
     - **safe_choice / safe_step 模式**（用于在 H 上沿分支走）。

> 一个 well-typed 的 mixed VC 从来不需要在 `entailer!.` 之前去碰 `safeExec`。
> 如果你发现需要这样做，多半是 witness 还没给完，或者 spatial 还没 `simpl`/`sep_apply` 到位。

### 4.1 “fast path”：safeExec hypothesis 已经能对上目标

这种情况只需要：

```coq
pre_process.
Exists ... .
entailer!.
+ (* spatial *) ... entailer!.
+ (* safeExec *)
  subst. clear - H_exec.
  unfold X_rel in H_exec.       (* 或 in *，按需 *)
  rewrite (whilebreak_unfold _ _) in H_exec.
  prog_nf in H_exec.
  exact H_exec.
```

### 4.2 需要在 H 上沿着 choice 走

```coq
unfold X_loop in H.
rewrite (whilebreak_unfold _ _) in H.
unfold X_body at 1 in H.
prog_nf in H.
safe_step H.
safe_choice_l H.            (* 或 safe_choice_r H *)
auto.                       (* 解掉 test 留下的小 pure 侧条件 *)
```

### 4.2.b 把 H 推到目标程序形态（H-destructuring 完整链）

> 这是 §1.4 的具体落地。`*_entail_wit_*` 中目标与上下文都是 `safeExec _ _ X`
> 时的「黄金路线」。

```coq
+ (* safeExec 子目标 *)
  unfold X_wrapper in H_exec.
  eapply safeExec_bind in H_exec as (X' & ? & H8).
  safe_choice_r H_exec.
  apply (H8 (LastSeen lvs) (inl param)) in H_exec.
  unfold X_inner in H_exec.
  rewrite (whilebreak_unfold _ _) in H_exec.
  unfold X_body in H_exec at 1.
  (* 目标侧也展开到同一层 *)
  unfold X_wrapper.
  unfold X_inner.
  revert H_exec. apply safeExec_proequiv.
  prog_nf.                              (* 多半到此结束 *)
  (* 如果 prog_nf 仍留下 bind-associativity 差距，加一条小 lemma： *)
  (* rewrite bind_bind_equiv. reflexivity. *)
```

### 4.3 需要让 hypothesis 退一步到目标（最常见的 entail_wit）

```coq
+ subst.
  clear - H_exec H_pure.
  unfold X_rel in *.
  rewrite (whilebreak_unfold _ _) in H_exec.
  prove_by_one_abs_step (witness_for_one_step).
  unfold X_body.
  abs_choice_left.            (* 或 abs_choice_right *)
  abs_test_step; [ lia | ].   (* 解掉 test 留下的小 pure 侧条件 *)
  abs_return_step.
```

### 4.4 derive high/low-level spec 系列

```coq
pre_process.
Exists ... .
eapply safeExec_bind in H as (X' & ? & ?).
Exists X'.
entailer!.
apply derivable1_wand_sepcon_adjoint.
Intros ret.
Exists ret.
entailer!.
(* 收尾 *)
apply safeExec_monad_Atrue_finnal.            (* 或 apply safeExec_return_Atrue_finnal in H. *)
```

---

## 5. 常见失败模式与排查

1. **`rewrite (whilebreak_unfold _ _) in H.` 改不动目标**
   → 检查 H 的程序头部是否真的是 `whilebreak`，如果是普通 wrapper，先 `unfold X_rel in H.`；
   如果是 `while` / `whileret`，改用对应的 `while_unfold` / `whileret_unfold`。
2. **`safe_choice_l H.` 报 “Cannot find the head pattern”**
   → 多半是 H 还没 `prog_nf in H`，或者 H 头部不是 `choice _ _`。
   先 `unfold X_body at 1 in H. prog_nf in H.`，再 `safe_choice_l H.`。
3. **`abs_choice_left.` 报 “Tactic failure”**
   → 目标不是 `_ -@ choice _ _ -⥅ _ ♯ _`，多半还差一步 `unfold X_body.` 或
   `prove_by_one_abs_step (...)` 没指定到位。先 `prove_by_one_abs_step (witness)`，再
   `unfold body. abs_choice_left.`。
4. **wand 推不动**：忘了 `apply derivable1_wand_sepcon_adjoint.` 或方向反了
   （目标里有 `-*` 用 `rewrite <-`；目标右侧是 `Q -* R` 用 `apply`）。
5. **明明 `entailer!.` 应该能消掉，但卡住了**：检查左右两侧 spatial predicate 是不是
   写成了同一层（必要时 `simpl sll`、`simpl sllseg`、`simpl sllbseg`），
   或先 `prop_apply (xxx_Zlength ...)` 抽长度事实。
6. **`exact H` 报 “Unable to unify”**：通常是 `prog_nf in H` 还没跑、或 H 与目标里
   wrapper 不在同一层（一边已 unfold、一边没 unfold）。先把两边 normalize 到同形态。
7. **手工拼 `safeExec_bind_reta` 之类的 ad-hoc 引理**：直接用
   `apply safeExec_bind in H as (X' & ? & ?).` 或 `prog_nf in H.`，
   两者已覆盖 bind reassoc / choice 分配 / ret-bind 简化。
8. **`eapply safeExec_bind.` 在目标上报 "Unable to unify"**
   → `safeExec_bind` 是**消去/反演**方向（前提 = `safeExec P (bind c1 c2) X`，
   结论 = `exists X', ...`），不能直接在 `safeExec P (bind c1 c2) X` 这样的
   *目标* 上 `eapply`。正确用法是 `eapply safeExec_bind in H_exec as (X' & ? & ?).`，
   把上下文里已有的 `safeExec ... (bind ...) X` 假设拆出来。
9. **死活找不到 `safe_step` / `safe_bind`**
   → 你已经走错了：项目里**没有**通用的 `safe` 一步执行引理。如果你在证
   `safeExec ... X`，回到 §1.4 / §4.2.b 的 H-destructuring 骨架；如果你在
   证 `safe σ c X`，几乎一定是因为前面错误 `unfold safeExec in *` 把抽象层
   撕开了——回退到 `unfold` 之前，用 `safeExec_bind in H` / `safe_choice_*` /
   `safeExec_test_bind` 等抽象层规则。
10. **`assert (Hbind : safeExec P (bind ...) X)` 然后卡在子证明里**
    → 见 §1.4。重新规划成"在已有 H_exec 上沿 in-H 链反向消去"，把 `assert`
    全部去掉；目标会通过 `revert; apply safeExec_proequiv` 自动连接到
    H_exec。

只要严格遵守上面 §1 的骨架与 §3 的 tactic 表，refinement / mixed VC
绝大多数都可以在 5–15 个 tactic 内收敛。
