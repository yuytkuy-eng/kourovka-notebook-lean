# Kourovka 20.11 的 Lean 4 形式化

**中文** · [English](README.en.md)

G. M. Bergman 在[《Kourovka Notebook》第 20.11 题](https://arxiv.org/pdf/1401.0300v52#page=161)中问，设 $F\le H$ 是自由群，且存在有限秩中间群。令 $r$ 为中间群的最小秩。秩为 $r$ 的中间群中是否存在最大元和最小元？两个这样的群生成的子群与它们的交是否仍有秩 $r$？

**四问的答案均为肯定。** 所有最小秩中间群组成非空有限子格。$F$ 和 $H$ 都可以有无限秩。

本工程在 Lean 中验证从有限生成情形到原题的归约，并证明下面的最优界。自由群的已知结果作为[显式假设](#形式化范围)传入。

## 保留全部最小秩中间群

记 $\mathcal C_H(F)$ 为所有最小秩中间群组成的集合。若有限集 $S\subseteq F$ 生成的子群与 $F$ 有相同的最小中间群秩，且 $\mathcal C_H(\langle S\rangle)=\mathcal C_H(F)$，就称 $S$ 为一组见证。

[`sharp`](MinimalRank/Sharp.lean) 给出见证的最少元素数

$$
w_H(F)=
\begin{cases}
r   & \operatorname{rk} F=r,\\
r+1 & \operatorname{rk} F>r.
\end{cases}
$$

第二种情形包括无限秩。如果要求从 $F$ 的一个非循环真正规子群中选取见证，则最少需要 $r+1$ 个元素。

## 核对命题

[MinimalRank.lean](MinimalRank.lean) 中的 `MinimalRank.of_fg_overgroup` 从原题给出的有限生成中间群出发，推得最小秩的存在和四项结论。

```lean
theorem of_fg_overgroup (T : FiniteResults H)
    (h : ∃ K : Subgroup H, F ≤ K ∧ Group.FG K) :
    ∃ r, IsMinRank F r ∧ (crit F r).Finite ∧ Stable (crit F r) ∧
      (∃ U, IsGreatest (crit F r) U) ∧ (∃ D, IsLeast (crit F r) D)
```

`IsMinRank F r` 同时说明有群达到秩 $r$ 且没有更小的秩。`crit F r` 按秩至多 $r$ 定义，在这个最小性条件下恰好是 $\mathcal C_H(F)$。`Stable` 给出生成群和交的封闭性。

| 模块 | 主要内容 |
| --- | --- |
| [Basic](MinimalRank/Basic.lean) | `atMost_iff_rank` 将生成元数上界对应到 mathlib 的 `Group.rank`。`exact_rank` 证明每个最小秩中间群的秩恰为 $r$。 |
| [Core](MinimalRank/Core.lean) | `greedy` 在 $F$ 中选出确定最小秩的 $r$ 个元素。`kourovka_20_11` 逐项列出四问的结论并证明有限性。 |
| [Diagonal](MinimalRank/Diagonal.lean) | `infinite_index` 证明，若压缩子群 $K$ 不包含非循环群 $F$，则 $F\cap K$ 在 $F$ 中的指数无限。 |
| [Sharp](MinimalRank/Sharp.lean) | `one_more` 用 Neumann 覆盖引理同时排除不包含 $F$ 的候选群。`sharp` 给出最优大小及下界。 |
| [Normal](MinimalRank/Normal.lean) | `normal_transfer` 证明非循环正规子群保留全部最小秩中间群。`restricted_sharp` 给出限制见证选取范围后的最优界。 |

## 形式化范围

原题四问只需导入 `MinimalRank.Core`。其中 `FiniteResults H` 包含两项针对有限生成子群的假设。

- `finite` 给出最小秩中间群族的有限性。每个这样的群都是代数扩张，故可应用 [Miasnikov、Ventura 和 Weil 的命题 3.7](https://arxiv.org/pdf/math/0610880#page=13)。
- `stable` 给出生成群和交的封闭性，见 [Jaikin-Zapirain 的推论 1.5](https://arxiv.org/pdf/2403.09515v2#page=3)。

最优界另用 `Diagonal H` 和 `IsMulTorsionFree H`。前者对压缩子群 $K$ 和 $g\notin K$ 给出 $\operatorname{rk}(K\cap g^{-1}Kg)\le 1$，取 $K$ 自身作为检验子群即可由[强惯性推论 3.13](https://arxiv.org/pdf/2403.09515v2#page=15)推出。后者要求正整数次幂映射为单射，在自由群中可由循环约化得到。工程保留了这些假设，未在 Lean 中重新证明它们对自由群成立。Neumann 的陪集覆盖引理直接取自 mathlib。

## 复核

项目固定使用 Lean 4.19.0 和 mathlib v4.19.0。安装 elan 后，在项目根目录执行以下命令。

```sh
lake exe cache get Mathlib.GroupTheory.Rank Mathlib.GroupTheory.CosetCover Mathlib.GroupTheory.SpecificGroups.Cyclic Mathlib.Algebra.Group.Torsion
lake --wfail build
lake env lean Statement.lean
lake env lean --run Audit.lean
```

[Statement.lean](Statement.lean) 打印定义、命题和公理依赖。[Audit.lean](Audit.lean) 在只有外部依赖的环境中重放 6 个模块的 76 条逻辑声明，跳过 3 个编译辅助声明，并拒绝项目自设公理。核对的 11 个定理只使用 `propext`、`Classical.choice` 和 `Quot.sound` 三项标准公理。上述数学假设可在命题的参数中逐项查看。

证明整理与 Lean 形式化由 OpenAI Codex 协助完成。
