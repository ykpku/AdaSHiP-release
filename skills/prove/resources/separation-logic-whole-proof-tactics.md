# Whole-proof Tactics

**术语说明**：
- 在证明结论 `P |-- Q` 中，`P` 称为**前条件**，`Q` 称为**后条件**。
- **前提**指 Coq 中的 Hypothesis（出现在分隔线 `===` 上方）。

下面所有 tactic 都已在 `SeparationLogic/SeparationLogic/CommonAssertion.v` 中验证存在，
是本项目证明 separation-logic VC 时唯一可使用的工具集。

---

## 1. `pre_process` / `pre_process_default`

**功能**：展开定义、引入变量与 universally-quantified `ALL`、提取前条件中能被 `Intros`
自动抽出的纯命题；最后会顺手尝试一次 `entailer!`。

**用途**：每个 `*_entail_wit_*` / `*_return_wit_*` / `*_which_implies_wit_*` /
`*_partial_solve_wit_*_pure` 证明的**第一步**。
- 一般 manual VC 用 `pre_process.`。
- `*strategy*proof.v` 系列文件用 `pre_process_default.`（在本项目里两者实现相同，但保持习惯）。

`pre_process` 会自动把后件 `ALL v, ...` 通过 `Intros_R` 引入；把 wand `Q -* R` 通过
`apply_sepcon_adjoint` 拆掉；并消去 `emp ** _` 之类的 fluff。

**注意**：`pre_process` 已经做了 `intros + Intros + 简单 entailer!`，所以你
**不要**再手动 `intros.`，也不要在它前面加任何东西。

---

## 2. `Intros` / `Intros x` / `Intros x y ...`

**功能**：从前条件中引入 `EX` 量化的变量、并把已有的 `[| P |]` 一起以 hypothesis 形式
推入 context。

- `Intros.`（无参）：只把前条件里所有 `[| P |]` 抽成新的 hypothesis（pure intros）。
- `Intros x.` / `Intros x y.`（最多 5 个名字）：依次把前条件最外层的 `EX` 引入并起名。

**示例（pure intros）**：

使用前：
```proof state
条件...
===============================
EX n, [|n > 0|] && sll p l |-- ...
```

使用：`Intros n.`

使用后：
```proof state
条件...
n : Z
H : n > 0
===============================
sll p l |-- ...
```

> 本项目**没有** `Intros_p` 这个 tactic：纯命题的引入由 `Intros` 一并完成；
> `pre_process` 也已经做过一次 `Intros`。

---

## 3. `Intros_r` / `Intros_R`

**功能**：从**后件**引入 universally quantified 变量（`ALL v, ...`）或右侧 EX。

- `Intros_r v.` / `Intros_r v1 v2 ...`：手动指定名字。
- `Intros_R.`（自动版）：反复把后件外层 `ALL p, ...` / `ALL p _, ...` 全部引入；
  `pre_process` 已经会调用一次。

主要用于 `derive_*_spec` 类目标里 `... |-- ALL ret, R` 这种形态。

---

## 4. `Exists x` / `Exists x y ...`

**功能**：实例化**后件**中的存在量词。最多支持 6 个 witness 一起给。

**示例**：

使用前：
```proof state
条件...
l_1 : list Z
l_2 : list Z
===============================
sll p l |-- EX l1 l2, [|l = l1 ++ l2|] && ...
```

使用：`Exists l_1 l_2.`

使用后：
```proof state
条件...
l_1 : list Z
l_2 : list Z
===============================
sll p l |-- [|l = l_1 ++ l_2|] && ...
```

也支持 `Exists_l x` 来给前条件里的 EX 提供 witness（很少用，多见于 `which_implies_wit`）。

---

## 5. `Left` / `Right` / `Split`

- **`Left`**：把 `P |-- Q || R` 变成 `P |-- Q`（等价 `rewrite <- derivable1_orp_intros1.`）。
- **`Right`**：把 `P |-- Q || R` 变成 `P |-- R`（等价 `rewrite <- derivable1_orp_intros2.`）。
- **`Split`**：把 `P || Q |-- R` 拆成两个子目标 `P |-- R` 与 `Q |-- R`
  （等价 `apply derivable1_orp_elim.`）。

也可以**连用**：`Left. Left.` / `Left. Right.` 用于多层嵌套 `||`。

---

## 6. `cancel`

**功能**：消去前后条件中所有形式相同的空间谓词。

**注意**：本项目的 `cancel` **不接受参数**——它会自动找前后条件里能配对的 spatial
predicate 并消去；如果想限定只消某一个，请用 `sep_remember` / `sepcon_lift` 或先
`simpl <Pred>` 把两侧化到同形态，再 `cancel.`。

**示例**：

使用前：
```proof state
条件...
===============================
sll p l ** sllseg p p nil |-- sllseg p p nil ** sll p l
```

使用：`cancel.`

使用后：目标解决（两侧空间谓词全部成功配对）。

---

## 7. `entailer!`

**功能**：一次性做 `asrt_simpl`（pure / and 化简、`emp` 消去、`||` 整理） + `andp_cancel`
（pure 拆分到子目标） + `simpl_entail` + `cancel` 尝试。

**用途**：选完 witness、做完关键 `sep_apply` 之后的**收尾 tactic**。
若 `entailer!.` 留下多个 pure 子目标，会**以 bullets `+` / `-` 的方式分别留给你**。

**示例**：

使用前：
```proof state
条件...
===============================
sll p l |-- [| l1 = l2 |] && [| n = 0 |] && sll p l
```

使用：`entailer!.`

使用后：
```
2 goals

子目标 1:
条件...
===============================
l1 = l2

子目标 2:
条件...
===============================
n = 0
```

> **本项目没有** `split_pures` / `split_pure_spatial` / `dump_pre_spatial`：
> 上面那种 pure 拆分是 `entailer!.` 自动完成的；当你来到 pure 子目标时，
> 已经处于 “只剩一个 Coq 命题” 的状态，直接用 `lia` / `tauto` / `auto` /
> `congruence` / `reflexivity` / `subst; simpl; ...` 等普通 Coq tactic 解决即可。

---

## 8. `sep_apply`

**功能**：把一条 separation-logic lemma `H : forall ..., C -> P ** Q |-- R` 应用到当前
**前条件**：在前条件中找到（按 sepcon list 匹配）`P ** Q` 形态后用 `R` 替换；
若 lemma 有 `Prop` 前提 `C`，会把 `C` 留作子目标（通常顺手用 `tauto` / `auto` / `lia` 解决）。

`sep_apply` 接受三种写法：

```coq
sep_apply lemma_name.                          (* 全自动找参数与匹配 *)
sep_apply (lemma_name a b c).                  (* 部分实例化关键参数 *)
sep_apply (lemma_name a b c); [ | tauto].      (* 留出主目标，侧条件用 tauto 关掉 *)
sep_apply lemma_name; [ | try tauto .. ].      (* 多个侧条件全部 try tauto *)
```

**示例 1（无前提）**：
```coq
Lemma sllseg_sll : forall x y l1 l2,
  sllseg x y l1 ** sll y l2 |-- sll x (l1 ++ l2).
```

使用前：
```proof state
===============================
sllseg p q l1 ** sll q l2 ** M |-- N
```

使用：`sep_apply sllseg_sll.`

使用后：
```proof state
===============================
sll p (l1 ++ l2) ** M |-- N
```

**示例 2（有前提）**：
```coq
Lemma sll_not_zero : forall x l,
  x <> NULL ->
  sll x l |--
    EX y a l0,
      [| l = a :: l0 |] &&
      &(x # "list" ->ₛ "data") # Int |-> a **
      &(x # "list" ->ₛ "next") # Ptr |-> y **
      sll y l0.
```

使用：`sep_apply (sll_not_zero p l); [ | tauto].`

会留下：
- 主目标：前条件中的 `sll p l` 被替换为 lemma 右侧。
- 侧条件 `p <> NULL`：被 `tauto` 立刻消去。

之后通常紧跟 `Intros y a l0.` 把右侧引入的 `EX y a l0` 提到 context。

> **本项目没有** `sep_apply_l_atomic` / `sep_apply_r_atomic`：
> 只有 `sep_apply`，作用对象是**前条件**。若想反向把后件的 `R` 用 lemma 反推成
> `P ** Q`，请把 lemma 写成 `R |-- P ** Q` 形态再 `sep_apply`，或者直接 `rewrite` 一个等价
> lemma `R --||-- P ** Q`。

---

## 9. `prop_apply`

**功能**：把一条 “从空间谓词抽纯事实” 的 lemma `H : forall ..., C -> P ** Q |-- [| R |]`
应用到当前前条件，**不消耗资源**，只在前条件里加入 `[| R |]`。

```coq
prop_apply lemma_name.                         (* 自动 *)
prop_apply (lemma_name a b).                   (* 部分实例化 *)
prop_apply (lemma_name a b); [ | tauto].
prop_apply lemma_name; Intros.                 (* 抽完立即用 Intros 把 [| R |] 提为 hypothesis *)
```

**示例**：
```coq
Lemma store_int_array_Zlength : forall p l,
  store_int_array p l |-- [| 0 <= Zlength l |].
```

使用：`prop_apply store_int_array_Zlength; Intros.`

使用后：context 里多出一个 `0 <= Zlength l` 的 hypothesis，前条件不变。

> **本项目没有** `prop_apply_p`：用 `prop_apply` + `Intros` 即可。

---

## 10. wand / `ALL` / 高阶 postcondition

```coq
apply derivable1_wand_sepcon_adjoint.
(* 把 P |-- Q -* R 转成 P ** Q |-- R *)

rewrite <- derivable1_wand_sepcon_adjoint.
(* 反向：把目标里的 -* 拆掉 *)

Intros_r v.        (* 从后件 ALL v, ... 引入 v *)
```

`pre_process` 已经会自动尝试 `apply_sepcon_adjoint` + `Intros_R`，多数 wand 目标会被
它一次性预处理掉；剩下的需要你显式调用上面这些。

---

## 11. 常用辅助工具

- `simpl sll.` / `simpl sllseg.` / `simpl sllbseg.` / `simpl dllseg.` —— 把指定 spatial
  predicate 在目标里展开**一层**递归定义；`cancel` / `entailer!` 之前常用。
- `subst.` —— 用上下文里的等式做替换，清掉冗余变量。
- `clear H1 H2 ...` —— 删掉无关 hypothesis，避免下一步被 `auto` / `tauto` 误用。
- `rewrite (some_eq) in H.` —— 用 `[| ... |]` 抽出来的等式调整 context。
- `assert (P) by ...` —— 在主线之外建立局部纯断言，常配合 `lia` / `nia` / `Zlength_*`。
- `assumption.` / `easy.` / `tauto.` / `auto.` / `lia.` / `nia.` / `congruence.` /
  `discriminate.` / `reflexivity.` —— pure 子目标的标准收尾 tactic。

