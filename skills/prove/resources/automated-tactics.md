# Automated Tactics

这个 resource 给 prove-agent 在需要更多细节时加载。主 `SKILL.md` 只保留短规则；
这里说明 `auto`、`eauto`、`tauto`、`discriminate`、`int_auto` 的适用场景和边界。

## 总体策略

很多 VC 的子目标不需要搜索具体 lemma。只要当前 goal 已经是普通 Coq 纯目标，
或者 `sep_apply` / `entailer!` 产生了简单 side condition，先用轻量自动化 tactic
尝试关闭，避免过早进入 `Search` / `Check` 循环。

推荐优先级：

```coq
assumption.
reflexivity.
discriminate.
tauto.
lia.
int_auto.
auto.
eauto.
```

不要机械地一次输出全部 tactic；根据当前 goal 形态选择 1-2 个最可能的 tactic。

## `auto.`

适合：

- goal 已接近已有 hint database 中的 lemma / assumption；
- `split`、`rewrite ... by ...`、简单分支收尾；
- 当前目标不是主要的算术、存在 witness 或复杂空间资源变换。

常见写法：

```coq
auto.
split; auto.
rewrite H by auto.
```

不适合：

- 需要猜 existential witness；
- 需要 `eapply` 留 metavariable；
- 目标主体仍是复杂 `|--` 分离逻辑 entailment。

## `eauto.`

适合：

- 当前 goal 可由 hint database 中的 lemma 链解决，但参数需要由后续子目标/合一填充；
- 已经显式 `eapply some_lemma` 后，剩余前提比较标准。

常见写法：

```coq
eauto.
eapply some_lemma; eauto.
```

注意：`eauto` 可能慢或实例化方向不稳定。如果失败，不要反复加深搜索；
改成 `Check` lemma 后显式给参数。

## `tauto.`

适合：

- 目标是纯 Prop 逻辑组合：`/\`、`\/`、`->`、`~`、`False` 等；
- 上下文中存在互相矛盾的纯命题，例如 `P` 和 `~ P`；
- `destruct` 后某个分支只剩纯逻辑矛盾。

常见写法：

```coq
tauto.
```

不适合：

- `Z` / 机器整数算术；
- 需要 rewrite、归纳、构造 witness；
- 主要目标还是空间 entailment `P |-- Q`。

## `discriminate.`

适合：

- 上下文里有明显不可能的构造子等式，例如 `S n = O`、`true = false`、
  `Some x = None`；
- `destruct` 后排除不可能分支；
- 枚举 operation / option / bool 后，由等式假设排除分支。

常见写法：

```coq
discriminate.
discriminate H.
destruct op; try discriminate.
```

如果等式两边是同一构造子但参数不同，应考虑 `injection`，不是 `discriminate`。

## `int_auto.`

这是本项目 `AUXLib/int_auto.v` 的 tactic，适合机器整数和 Z 范围目标。

适合：

- `Int64.repr` / `Int64.signed` / `Int64.unsigned` / `unsigned_last_nbits`
  相关边界；
- CompCert 风格整数范围、repr 相等、无符号/有符号范围；
- `zle` / `zlt` / `zeq` 分支后的整数约束；
- 普通 `lia` 不能直接处理的项目整数化简目标。

常见写法：

```coq
int_auto.
```

与 `tauto` 区分：

- `tauto` 处理命题逻辑形状；
- `int_auto` 处理 Int64/Z/范围和机器整数化简。

## 使用边界

- 如果当前 goal 仍包含明显空间主体（例如 `_ ** _ |-- _ ** _`），不要先盲目
  `auto/eauto/tauto`；应先 `entailer!` 或 `cancel`/`sep_apply` 把目标化成纯
  side condition（注意：`split_pure_spatial` / `dump_pre_spatial` 在本项目
  不存在，见 SKILL.md 写法约定 5）。
- 如果目标是纯线性算术，优先 `lia.`。
- 如果目标包含机器整数/bit/mod/repr，优先 `int_auto.`，必要时先
  `unfold unsigned_last_nbits.`。
- 如果目标是构造子矛盾，优先 `discriminate.`。
- 如果目标是纯逻辑组合，优先 `tauto.`。
- 如果这些轻量 tactic 失败一次，不要在同一 proof state 中重复同一个 tactic；
  换 tactic 或回到 idea-agent 修订思路。
