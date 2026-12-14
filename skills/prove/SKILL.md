---
name: vc-separation-logic-tactics
description: prove-agent 专用：根据proof状态、当前某一步的证明步骤或思路，生成若干条证明代码。
agents: [prove]
when_to_use: 获知当前proof state和某一步的证明步骤，以及完成该步骤后的预期目标proof state，需要生成实现该证明步骤，达成从当前proof state到预期目标proof state的证明代码时。
priority_base: 10
triggers:
  - type: always
    priority: 20
resources:
  - separation-logic-whole-proof-tactics.md
  - automated-tactics.md
  - monadbasic.v
  - safeexec_lib.v
  - cases/sll_proof_manual.v
  - cases/sum_proof_manual.v
  - cases/functional_queue_proof_manual.v
---

# VC Separation Logic Tactics

这个 skill 是给 **prove-agent** 用的。它根据idea agent 给出的证明思路的当前步骤，关注“实际发给 Rocq MCP 的 tactic”。

## 推荐工作流
虽然只是生成一段局部的证明代码，但是也要了解整个证明工作流

```coq
Lemma proof_of_xxx_entail_wit_n : xxx_entail_wit_n.
Proof.
  pre_process.                              (* 第一步 *)
  (* 1. 必要的 LHS 变形：先抽纯事实，再 view-shift *)
  prop_apply some_length_lemma; Intros.
  sep_apply (some_split_lemma p l); [ | tauto].
  Intros y a l0.                            (* 把 sep_apply 引入的 EX 提出 *)
  (* 2. 给 RHS witness *)
  Exists ... ... .
  (* 3. 收尾 *)
  entailer!.
  + (* 留下的 spatial 子目标 *)
    sep_apply (some_merge_lemma ...); entailer!.
  + (* 留下的 pure 子目标 *)
    rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
Qed.
```

### 要点：

1. 第一步 `pre_process.`（strategy 文件用 `pre_process_default.`），不要省。
2. 选 witness 之前如果需要先把 LHS 形态搞对，先 `prop_apply` 抽纯事实，再 `sep_apply` 做 view shift；不要在这之后还遗忘 `Intros` 把 `sep_apply` 引入的 `EX` 提出。
3. `Exists ...` 之后用 `entailer!.` 收尾，剩下的 pure / spatial 子目标用 bullets `+`/`-` 处理。
4. pure 子目标已经是普通 Coq 命题，直接用 `entailer!` / `assumption.` / `easy.` / `tauto.` / `auto.` / `eauto.`/ `int_auto.`/ `lia.` / `nia.` / `congruence.` /
  `discriminate.` / `reflexivity.`/ `subst; ...` 解决。
5. 如果 proof state 中有 `safeExec P (bind c k) X`、`safeExec P (choice c1 c2) X`、`safeExec P (test ...) X`，或者前件中的执行语义需要和后件执行语义对齐时，若 tactic 生成卡住，优先加载 monad 基础库`<load_resource skill="vc-separation-logic-tactics" file="monadbasic.v"/>`和 safeExec 规则库`<load_resource skill="vc-separation-logic-tactics" file="safeexec_lib.v"/>`，参考相关定义和直接使用的lemma。实现这类步骤时优先在已有 `safeExec` 假设上使用 `safeExec_bind`、`safe_choice_l/r`、`safeExec_test_bind`、`whilebreak_unfold`、`prog_nf in H` 推进；除非当前 goal 本身就是低层程序语义等价，不要主动切换到函数外延性、命题外延性或手工展开所有 `bind` / `choice` / `test` 的逐点语义证明。

   **关键方向规则（避免常见死路）**：

   - `safeExec_bind` 的 statement 形如 `safeExec P (bind c1 c2) X -> exists X', safeExec P c1 X' /\ ...`，是**消去/反演方向**。永远以 `eapply safeExec_bind in H_exec as (X' & ? & H_cont).` 的形式使用，**不要** `eapply safeExec_bind` 直接拼目标——后者一定 unify 失败。
   - 同理 `safe_choice_l H` / `safe_choice_r H` 是作用在**已有假设 H** 上的 tactic（封装了 `apply safeExec_choice_l/r in H`），不是构造目标的反向规则。
   - 当目标是 `safeExec P G X` 且上下文里已经有一条 `H_exec : safeExec P H_prog X`，而 `H_prog` 和 `G` 在做完若干 `unfold` + `whilebreak_unfold` + bind-associativity 之后是程序等价的——**优先**走「在 H_exec 上沿 in-H 链反向消去」+ `revert H_exec; apply safeExec_proequiv` 收尾，**不要** `assert (Hbind : safeExec ...)` 从零再造一个新的 `safeExec` 子目标。从零造 `safeExec` 几乎一定要从 atomic 命令的一步执行/底层 `safe` 关系语义开始证，而项目里**没有** `safe_step` / `safe_bind` 这类通用引理来接住这条路。
   - **不要过早 `safeExec_proequiv`**：如果当前 goal 仍是 `safeExec P (x <- atomic_xxx;; k x) X`，而 `H_exec` 还停留在 `safeExec P (Wrapper ... retval) X`，不要直接 `revert H_exec; apply safeExec_proequiv`。这会把证明降成巨大的 `choice/test/atomic/bind` 程序等价。必须先在 `H_exec` 上做 `unfold Wrapper in H_exec; eapply safeExec_bind in H_exec ...; safe_choice_* H_exec; apply (H_cont ...) in H_exec; ...`，把 H 的程序推到接近目标后再收尾。

   典型 in-H 反向消去链（应对 `*_entail_wit_*` 中 `safeExec ... (bind atomic_xxx k) X` 类目标）：

   ```coq
   (* 假设 H1 : safeExec (LastSeen lvs) (X_wrapper endTime retval) X，目标是
      safeExec (LastSeen lvs) (x <- atomic_xxx ;; X_wrapper_inner endTime x) X *)
   unfold X_wrapper in H1.
   eapply safeExec_bind in H1 as (X' & ? & H8).
   safe_choice_r H1.                              (* 或 safe_choice_l H1，按 pure 条件挑 *)
   apply (H8 (LastSeen lvs) (inl param)) in H1.   (* 把 continuation 喂回去 *)
   unfold X_wrapper_inner in H1.
   rewrite (whilebreak_unfold _ _) in H1.
   unfold X_body in H1 at 1.
   unfold X_wrapper.                              (* 目标侧也展开到同一层 *)
   unfold X_wrapper_inner.
   revert H1. apply safeExec_proequiv.
   prog_nf.                                       (* 多半到此结束 *)
   (* 若 prog_nf 仍留 bind-associativity 差距，再 rewrite bind_bind_equiv. reflexivity. *)
   ```

   **死路警告**：以下两类写法在本项目里几乎一定失败，看到这种 plan 要主动改写：

   ```coq
   (* 死路 1：eapply 反向规则到目标 *)
   eapply safeExec_bind.       (* 报 Unable to unify "exists X', ..." with goal *)

   (* 死路 2：unfold safeExec / 进入底层 safe 关系语义 *)
   unfold safeExec in *.
   destruct H1 as [sigma [HLast Hsafe]].
   exists sigma; split; [exact HLast | ].
   intros r sigma' Hexec.       (* 紧接着会去找不存在的 safe_step / safe_bind *)
   ```

---

### 示例证明

```coq
Lemma proof_of_length_entail_wit_2 : length_entail_wit_2.
Proof.
  pre_process.
  Exists (l1_2 ++ (p_data :: nil)) l3.
  entailer!; simpl.
  - sep_apply sllseg_len1; try easy.
    rewrite logic_equiv_sepcon_comm.
    sep_apply sllseg_sllseg.
    easy.
  - rewrite Zlength_app.
    rewrite <- H2.
    rewrite Zlength_cons. rewrite Zlength_nil. lia.
  - rewrite H1, H; clear H H1.
    rename l1_2 into l1.
    revert l1 H2.
    induction l3; intros; simpl.
    + rewrite app_nil_r. auto.
    + rewrite <- app_assoc. simpl. f_equal.
Qed.
```

观察这一证明的几个要点：

- 第一步是 `pre_process.`，没有手动 `intros`、没有 `Intros_p`。
- `Exists` 一次性给两个 witness。
- 紧接 `entailer!; simpl.`：`entailer!` 拆出 pure 与 spatial 子目标，`simpl` 把空间侧的 `sllseg ... (l1_2 ++ p_data :: nil)` 展开一层。
- 三个 `-` bullet 子目标分别是：
  1. spatial 子目标：用 `sep_apply sllseg_len1; try easy.` 把单元素 `sllseg` 拼好；
     `rewrite logic_equiv_sepcon_comm.` 调整顺序；再 `sep_apply sllseg_sllseg.` 合并段；
     `easy.` 收尾。
  2. pure 子目标 `Zlength`：标准 list 长度恒等式 + `lia`。
  3. pure 子目标 `l = (l1 ++ p_data :: nil) ++ l3`：列表归纳 + `rewrite <- app_assoc.`。

整套证明里没有出现任何 `split_pures` / `split_pure_spatial` /
`dump_pre_spatial` / `sep_apply_l_atomic` / `sep_apply_r_atomic` /
`prop_apply_p` / `cancel <参数>` / `Intros_p` —— 这些不是本项目的 tactic，
不要在生成的脚本里写它们。

> 需要看上面这个示例的完整源文件、以及更多同模块的 `Exists` / `simpl sll[seg]` /
> `sep_apply (X); [ | tauto]. Intros ...` / `entailer!` / bullets 套路时，
> 加载：
> `<load_resource skill="vc-separation-logic-tactics" file="cases/sll_proof_manual.v"/>`

## 基本tactic

下面只列“几乎每个 VC 都会用到”的 tactic 与必须遵守的写法约定。如果需要完整的说明、示例与反例见 `<load_resource skill="vc-separation-logic-tactics" file="separation-logic-whole-proof-tactics.md"/>`。

### 速查表

| tactic | 作用 | 关键写法 |
|---|---|---|
| `pre_process.` / `pre_process_default.` | 第一步：unfold 顶层定义、`intros`、`Intros`（pure intros）、`Intros_R`（后件 `ALL`）、`apply_sepcon_adjoint`（wand）、消 `emp`，最后顺手 `entailer!` | strategy 文件用 `pre_process_default.`，其他用 `pre_process.`。**不要**自己再 `intros.` |
| `Intros [x [y ...]]` | 引入前条件最外层 `EX`，并把 `[\| P \|]` 一起抽成 hypothesis | 无参 `Intros.` 只做 pure intros |
| `Intros_r v` / `Intros_R` | 引入后件 `ALL v, ...`（手动 / 自动） | 多用于 `derive_*_spec` |
| `Exists x [y ...]` | 给后件 `EX` 提供 witness，最多 6 个一起给 | `Exists_l x` 给前件 EX |
| `Left.` / `Right.` / `Split.` | 后件 `Q \|\| R` 选左/右；前件 `P \|\| Q` 拆两个子目标 | 可连用 `Left. Left.` 多层 disjunction |
| `cancel.` | 自动配对消去前后形式相同的空间谓词 | **不接受参数**——想限定就先 `simpl <Pred>` 把两侧化到同形态 |
| `entailer!.` | `asrt_simpl + andp_cancel + simpl_entail + cancel`：拆 pure 子目标、消空间 | 收尾 tactic；剩余 pure / spatial 留 bullets `+`/`-` |
| `sep_apply lemma` | 用 `lemma : ... -> P ** Q \|-- R` 把前件中的 `P ** Q` 替换为 `R`；侧条件留作子目标 | `sep_apply (lemma a b); [ \| tauto].` 或 `sep_apply lemma; [ \| try tauto .. ].`；引入 `EX` 后立即 `Intros y a l0.` |
| `prop_apply lemma` | 用 `lemma : ... -> P ** Q \|-- [\| R \|]` 把 `[\| R \|]` 加到前件，**不消耗资源** | 通常 `prop_apply lemma; Intros.` 一并提为 hypothesis |
| `apply derivable1_wand_sepcon_adjoint.` / `rewrite <- derivable1_wand_sepcon_adjoint.` | 处理 wand `Q -* R`：正向把 `P \|-- Q -* R` 转 `P ** Q \|-- R`，反向去掉目标里的 `-*` | `pre_process` 已经会自动尝试一次 |
| `csimpl.` | 化简 C 表达式/结构体字段访问/record 常量展开后的地址和值表达式 | `unfold storeStruct, concrete_record. csimpl. simpl. entailer!.`；不要手写 `change` 字段地址子项 |
| `simpl <Pred>.` | 把 `sll` / `sllseg` / `sllbseg` / `dllseg` 等 spatial predicate 在目标里展开**一层** | `cancel`/`entailer!` 之前常用 |

### 写法约定（违反这些会直接报错）

1. **第一步必须是 `pre_process.`** 或 `pre_process_default.`（strategy 文件）。不要再加 `intros.` / `Intros.`。
2. **`cancel` 没有参数**。`cancel <Pred>.` / `cancel emp.` 都会报错；用 `cancel.` 或先 `simpl <Pred>` 再 `cancel.`。
3. **`sep_apply` 引入新 `EX` 后必须 `Intros`**：`sep_apply (sll_not_zero p l); [ | tauto]. Intros y a l0.`，否则下一步 `EX` 仍粘在前件里。
4. **`prop_apply` 不会自动 `Intros`**：典型用法 `prop_apply some_length_lemma; Intros.`。
5. **本项目不存在以下 tactic，永远不要写**：`split_pures` / `split_pure_spatial` / `dump_pre_spatial` / `Intros_p` / `sep_apply_l_atomic` / `sep_apply_r_atomic` / `prop_apply_p` / `cancel <参数>`。如果你在 `idea-agent` 的提示里看到它们，请用速查表中的等价写法替代。
6. **wand 目标先看 `pre_process` 是否已处理**。若仍残留 `-*`：目标右侧出现 `Q -* R` 用 `apply derivable1_wand_sepcon_adjoint.`，前件出现 `Q -* R` 用 `rewrite <- derivable1_wand_sepcon_adjoint.` 后再 `Intros ret`。
7. **结构体字段地址不要手写 `change`**：如果 goal 中残留
   `&( &( "g") # "Struct" ->ₛ "field")` 与 `&( &( "g") ->ₛ "field")`
   的差异，先找是否漏了 `unfold concrete_record` / `csimpl.` / `simpl.`。
   直接对字段地址或整个 points-to 做 `change`/`replace` 很容易把
   `RE_addr_of "g"` 放到期望 `addr` 的位置，产生类型错误；正确路线通常是
   `unfold storeArchTick, arch_init_timer. csimpl. simpl. entailer!.`

### 何时 LHS 变形 / 何时 RHS witness

- 当**前条件还不够细**（缺纯事实、空间形态没拆开）：先 `prop_apply ...; Intros.` 抽纯事实，再 `sep_apply (... ); [ \| tauto]. Intros ...` 做 view shift。
- 当**前条件已经够用**：直接 `Exists ...` 给后件 witness，再 `entailer!.`。
- 当 `entailer!.` 卡住：检查左右两侧 spatial predicate 是否在同一层（`simpl sll` / `simpl sllseg` / `simpl sllbseg`），或先 `prop_apply (xxx_Zlength ...)` 抽长度事实。
- 当 `exact H` / `cancel` 不能匹配：通常是某一侧 wrapper / loop body 还没 `unfold` 或 `simpl` 到同形态。

### 自动化 tactic

`entailer!` / `assumption.` / `easy.` / `tauto.` / `auto.` / `eauto.`/ `int_auto.`/ `lia.` / `nia.` / `congruence.` /
  `discriminate.` / `reflexivity.` / `subst`  如果需要适合什么场景、它们的边界与典型踩坑信息，请按需加载：
`<load_resource skill="vc-separation-logic-tactics" file="automated-tactics.md"/>`

## `Search` 找已有 lemma

当当前 step 明确要求寻找 lemma，或上一轮 `sep_apply` / `rewrite` 因找不到名字、方向不对、无法统一而失败时，可以先输出一条 Coq `Search` 命令作为下一步探索：

```coq
Search store_char_array.
Search (_ |-- _).
Search (_ ** _ |-- _).
Search (Zlength (_ ++ _)).
```

搜索策略必须从“少约束”开始，逐步收窄：

1. **一次只输出一条 Search**，不要在一个 code block 里连续输出多条查询。
2. **先搜最短、最稳定的关键词**：优先 predicate 名或已知 lemma 名前缀。
3. 如果结果太多，再增加一个操作词（如 `split` / `merge` / `length`）。
4. 如果报错或无结果，下一轮要**减少约束**，不要把更多猜测词叠上去。
5. 不要搜索完整猜测出来的 lemma 名，除非它已经由 Search 结果或项目上下文确认存在。

推荐顺序示例：

```coq
Search store_char_array.
```

若结果太多，再：

```coq
Search store_char_array split.
```

若仍找不到 split，再换一个短词：

```coq
Search missing_i.
```

避免这些过窄或易错写法：

```coq
Search store_char_array store_char_array_missing_i_rec Znth.
Search store_char_array_missing_i_rec store_array.
Search "store_char_array_missing_i_rec".
Check store_char_array_missing_i_rec_split.
```

### 1. 关键词优先来自：

- entailment 两侧的 predicate 名：如 `sll`、`sllseg`、`store_task`、`used_sem`
- operation 名：`split`、`merge`、`tail`、`head`、`app`
- list/array 函数：`Zlength`、`Znth`、`firstn`、`skipn`
- 目标形态：`_ |-- _`、`_ ** _ |-- _`、`_ |-- _ ** _`

如果 `Search` 返回过多结果，下一步只加一个第二关键词、pattern constraint 或 `inside <module>`。如果 `Search` 报错，先换成更短关键词；不要立刻转成
`Check <猜测lemma名>`。

**`Search <常量>` 结果为空 ≠ 没有可用引理**。`Search c` 只匹配陈述里**直接出现
c** 的引理；很多谓词是包装定义（例如 `store_undef_char_array_rec` 展开为
`store_undef_array_rec`），库中引理全部以底层常量陈述。此时应 `Print c.` 看定义体，
然后改为 Search 定义体中真正的底层头常量（系统会在空 Search 后自动附上 Print 结果，
直接利用它，不要再对同一个包装名换关键词重搜）。


### 2. 验证候选 lemma

使用候选前先检查四点：

1. **签名匹配**：lemma 的 head predicate / function 是否和当前 goal 一致。
2. **前提可证**：所有 `->` 前提是否能由当前假设、`lia`、`assumption`、`auto` 解决。
3. **方向正确**：`P |-- Q` 可用于把前件 `P` 变成 `Q`；等式 lemma 可 `rewrite`。
4. **参数能实例化**：forall 参数是否都能从当前变量填出。

常见使用方式：

```coq
sep_apply candidate_lemma.
sep_apply (candidate_lemma x y z).
rewrite candidate_eq.
rewrite <- candidate_eq.
```

有前提时通常会产生子目标，后续直接用普通 Coq tactic 收尾即可，例如：

```coq
lia.
assumption.
tauto.
```

如果侧条件可以一句话解决，更紧凑的写法是把它写在 `; [ | tauto].` / `; [ | try tauto ..].` / `; auto.` 里：

```coq
sep_apply (candidate_lemma x y z); [ | tauto].
prop_apply (some_length_lemma p l); Intros.
```

### 3. 候选不适用时

- 方向错：搜索 `_rev`、`_merge`、`_split`、`_combine` 变体，或尝试反向 rewrite。
- 前提太强：搜索 weaker lemma，或让 idea-agent 修订当前计划先证明前提。
- 类型不统一：检查是否需要显式参数或 type parameter。
- 搜索不到：告诉 idea-agent“需要新增辅助 lemma”，并在 commentary 中说明关键词和目标转换。

### 4. 新辅助 lemma 的形状

如果 idea-agent 已明确要求新增 lemma，建议 statement 采用以下常见模式之一：

```coq
(* split compound predicate *)
Lemma <predicate>_split : forall ...,
  <combined_predicate> |-- <part1> ** <part2>.

(* merge predicates back *)
Lemma <predicate>_merge : forall ...,
  <part1> ** <part2> |-- <combined_predicate>.

(* extract pure fact *)
Lemma <predicate>_pure : forall ...,
  <predicate> x |-- [| <condition> |] && <predicate> x.

(* map get/split *)
Lemma <predicate>_map_get : forall ... k v,
  <map_predicate> m |-- <one_predicate> k v ** <map_without_k> m k.
```

proof_manual 中使用新 lemma 前，必须确保对应 `lib/<module>.v` 已被 import。如果当前 prove-agent 不能编辑 lib，只能请求 idea-agent/上层流程新增，不要在 tactic 输出里伪造不存在的 lemma。


## 输出粒度要求

- 一次只输出当前 证明步骤 需要的若干条 tactic，不对tactic数量做限制，其中可以包含“.”来结束上一个tactic子句，也可以用“;”连接多个tactic子句，具体根据需要而定。
- 如果 goal 需要先拆分，再处理子目标，优先只输出拆分 tactic，让 idea-agent 观察新状态。
- 不需要把整个 proof script 一次性写完，达到该证明步骤的预期proof state 即可。
- 不要输出 `Proof.` / `Qed.` / `Admitted.`。

## 常见修复

- `cancel` 失败：说明前后空间谓词不完全相同，先用 `sep_apply` 或 `rewrite` 做形态对齐；或先 `simpl <Pred>.` 把两侧拉到同一层再 `cancel.`。也别忘了 `cancel` 没有参数。
- `sep_apply` 找不到引理或 unify 不上：换成当前项目中已有 lemma；用部分实例化 `sep_apply (lemma a b c).`；侧条件多用 `; [ | tauto].` 或 `; [ | try tauto ..].` 一并消掉。
- `entailer!.` 没把空间消干净：左右两侧 spatial predicate 不在同一层——先 `simpl sll` / `simpl sllseg` / `simpl sllbseg`；或先 `prop_apply (xxx_Zlength ...); Intros.` 抽长度事实再继续。
- `entailer!.` 之后还剩 `... |-- [| P |]` 这种 pure-only 目标：直接用普通 Coq tactic（`lia` / `tauto` / `assumption` / `congruence`）收尾，不要找 `dump_pre_spatial` 这类不存在的 tactic。
- `sep_apply` 引入了新的 `EX y a l0` 但没提出来：紧跟 `Intros y a l0.` 把它们抽到 context。
- 需要证明长度/算术：`rewrite Zlength_app`、`rewrite Zlength_cons`、`rewrite Zlength_nil`、`lia.`。
- 目标含 list append：常用 `rewrite <- app_assoc`、`simpl`、`reflexivity`。


## Retry 失败诊断分类学（retry 模式用）

当同一步骤已经失败过、进入 retry 模式时，先给失败归类，再决定「tactic 层最小修正」还是「升级到 plan 修订」。类别标签与判定标准：

| 类别 | 含义 | 可否在 tactic 层修复 | 修复路线 |
|---|---|---|---|
| `unification` | term 形态对不上（缺 unfold / 缺显式参数 / wrapper 没展开） | 可以 | 优先 `unfold <wrapper> in *`；给 lemma 加显式参数；把 `eapply` 改成 `apply ... with (...)` |
| `name_missing` | lemma / hypothesis / constructor 名不存在 | 可以 | 先 `Search` / `Check` 确认真实名字再用；不要继续猜名字 |
| `direction` | tactic 用法方向反了 | 可以 | `eapply L` 改成 `eapply L in H_xxx`；`rewrite L` 改成 `rewrite <- L` |
| `arity_implicit` | 参数数量或隐式参数错 | 可以 | 用 `Check L.` 看签名后补齐/调整参数 |
| `abstraction_layer` | 在 safeExec / monad 抽象层做了底层 unfold（或反之） | 可以 | 回到本 skill「关键方向规则」中的 in-H 反向消去路线，不要再做底层 unfold |
| `missing_premise` | 缺一条作为前提的 lemma / 假设 | 一般不能 | 如果 prev_failures 里已经 `Search` 过且无结果，硬试是浪费预算——升级 |
| `wrong_path` | 思路本身就不对，再修 tactic 也救不回来 | 不能 | 升级到 plan 修订 |

判定为 `missing_premise` 或 `wrong_path` 时，按 orchestrator 协议输出
`NEEDS_PLAN_REVISION: <原因>` 升级信号，不要再硬试 tactic。

## 需要更详细资料时

- 自动化 tactic 选择与边界：
  `<load_resource skill="vc-separation-logic-tactics" file="automated-tactics.md"/>`
- 完整 whole-proof tactic 文档：
  `<load_resource skill="vc-separation-logic-tactics" file="separation-logic-whole-proof-tactics.md"/>`
- 完整 manual proof 案例（按当前 VC 类型挑一份加载即可，不要同时拉多份）：
  - 单链表 / `sllseg` / `Exists` + `simpl sll` + `sep_apply (X); [ | tauto]. Intros ...` 的典型套路：
    `<load_resource skill="vc-separation-logic-tactics" file="cases/sll_proof_manual.v"/>`
  - int array / `prop_apply store_int_array_length; entailer!` / `sep_apply (store_int_array_split|merge); [ | tauto]` / `destruct (Z.eq_dec ...)` + `lia/nia` 的纯算术配合：
    `<load_resource skill="vc-separation-logic-tactics" file="cases/sum_proof_manual.v"/>`
  - `which_implies_wit` / queue / `unfold store_queue. Intros p1 p2 l1 l2. Exists ... entailer!` 的拆封装-给 witness-收尾套路：
    `<load_resource skill="vc-separation-logic-tactics" file="cases/functional_queue_proof_manual.v"/>`

