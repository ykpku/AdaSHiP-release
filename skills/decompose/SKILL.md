---
name: chip-decomposition
description: decompose-agent 专用：把复杂分离逻辑 VC 拆成"带 admit 洞的形式化证明骨架"（CHiP 支柱 1）。判定简单/复杂由 triage 负责，具体洞证明仍由 prove-agent 完成。
agents: [decompose-skeleton, decompose-triage]
when_to_use: |
  当 CHiP 分解器需要 (a) 判断一条定理走直接线性证明还是走分解路线，或
  (b) 为一条复杂定理产出一个每个洞都用 `by admit` 占位、整体可编译通过的
  形式化证明骨架时使用。
priority_base: 12
triggers:
  - type: always
    priority: 22
---

# CHiP 结构化分解（带 admit 洞的形式化骨架）

这个 skill 服务于 CHiP（Contract-checked Hierarchical Proving）的**分解器**。
核心思想：不再输出线性 step 列表，而是输出一个**形式化骨架**——一段真实的
Coq/Rocq tactic 脚本，其中每个相对独立的子义务都被抽象成一个命名的
`assert (Hk : <确切命题>) by admit.`。因为骨架在**每个洞都 admit** 的情况下
仍能整体关闭所有目标，所以每个洞的接口（确切 Coq 命题）与"洞如何组合回原目标"
都被编译器机器检查过——**组合环节零失败 (correct by construction)**。

## 1. triage（decompose-triage）

只判断路线，不写骨架：

- `direct`：目标简单，预计一条较短线性链即可证完（单一 side condition、被命名的
  VC 常量展开后是小算术/纯命题、没有多段 `safeExec_bind`、没有多个独立 `**`
  子蕴含、没有需要分别处理的析取）。→ 交给线性 prove 循环最划算。
- `decompose`：目标结构上天然可分（多个相对独立 `**` 空间子块、`safeExec`/bind/
  choice 精化链、需要 case-split 的析取、多个互相独立的中间断言）。

判据是**结构可分解性**而非行数。拿不准且目标明显偏大/含多个 `**`/`safeExec` 时选
`decompose`。

## 2. 骨架契约（decompose-skeleton，必须严格遵守）

1. **带 admit 可编译**：骨架从定理初始状态开始，把每个洞写成 `by admit`，整体必须
   关闭所有目标（rocq 无剩余 goal、无 error）。这一步一旦通过，接口与组合就被机器
   验证了。
2. **每个洞 = 一个命名断言**：`assert (Hchipk : <PROP>) by admit.`
   - 洞名**必须用 `Hchip1`, `Hchip2` …**（带 `Hchip` 前缀）。**禁止**用裸的
     `H1`/`H2`/`H`/`H0`——`pre_process` 后上下文已有 `H`、`H0`、`H1`…，裸名会触发
     `Hk is already used` 编译错误。
   - `<PROP>` 必须在该 assert 位置的**当前局部上下文**里类型正确（可引用前缀
     tactic 引入的变量/假设）。若系统给了「预处理后真实证明状态」，严格按其中的
     变量/假设名书写，不要臆造名字；若没给，只引用能从定理陈述 / 初始 goal
     推断出确实存在的名字，并按骨架验证反馈修正。
   - 每个洞应是**相对独立、可单独证明**的子义务。
3. **除 `by admit` 洞外禁止任何 `admit.`/`Admitted.`**。最后的组合尾必须用
   `Hchip1..Hchipn` + 廉价自动化（`entailer!` / `lia` / `auto` / `exact Hchipk` /
   `apply Hchipk`）关闭剩余目标。
4. **起手预处理，且不重复引入已绑定变量**：除非初始状态已在预处理之后，第一条通常
   是 `pre_process.`（strategy proof 用 `pre_process_default.`）。`pre_process` 已经
   引入了 `forall`/程序变量（如 `src_pre`）与前件纯事实——**不要**再 `intros`/
   `Intros`/`Exists` 这些已存在的变量，否则报 `X is already used`。仅当右件确有未引入
   的存在量词 witness 时才 `Exists <witness>`。

## 3. 领域特定的切法（按分离逻辑资源结构切）

- **按 `**` 框架拆空间子蕴含**：`P1 ** P2 ** [| pure |] |-- EX x, Q1 ** Q2 ** [| se |]`
  → 先 `Exists` 选 witness，再把 `P1 |-- Q1`、`P2 |-- Q2` 各做成一个洞，纯条件与
  safeExec 各做一个洞，组合尾用 `entailer!; [exact H1 | exact H2 | ...]`。
- **按 `safeExec_bind` 链分段拆精化目标**：把 `x <- atomic_a;; k x` 的每一段
  refinement 保持性做成一个洞（洞命题写成对应的 `safeExec ...` 保持关系）。
- **按析取做 case-split**：`A \/ B` → 每个分支一个（或多个）洞。

## 4. 洞粒度

- 不要把整段证明塞进**一个**洞（失去分解意义），也不要切得过碎导致洞的命题写不对
  或彼此耦合。通常 **2–6 个洞**合适。
- 宁可洞稍大也要保证：(a) 带 admit 骨架能编译；(b) 每个洞单独可证。
- 洞命题应停在**足够的抽象层级**（entailment / program equivalence / safeExec
  保持 / 分支执行规则），不要无故降到逐点语义、函数外延性或手工展开所有组合子。

## 5. 收到验证失败反馈时

系统会把"骨架（带 admit）未能关闭所有目标 / 报错"的具体信息回传。针对报错修正：

- 报 `The reference X was not found` / 类型错误 → 修正洞命题使其在该上下文类型正确，
  或补齐前缀预处理/`Exists`/`Intros`。
- 报仍有剩余 goal → 组合尾没覆盖所有分支；补 `[ e1 | e2 | ... ]` 或增加洞。
- 报 combinator 里出现 `admit` → 把该处真实义务改写成一个命名洞。

然后**重新输出完整骨架**（单个 `skeleton` 字符串，`\n` 分隔句子；不带
`Proof.`/`Qed.`）。

## 6. 一个骨架示例

```coq
pre_process.
Exists g_sysClock_3 lvs2_4.
assert (Hchip1 : store_uint_array p 4 l) by admit.        (* 空间子蕴含 A *)
assert (Hchip2 : safeExec (LastSeen ls) (atomic_pend x) Q) by admit.  (* 精化链 *)
entailer!; [exact Hchip1 | exact Hchip2 | lia].
```

每个洞随后由 prove-agent 在"重放前缀 + `assert (Hchipk : PROP).` 聚焦 goal 1"的独立
会话里分别证明；证完的洞会被物化为 lemma_knowledge，供后续/断点续证复用。
