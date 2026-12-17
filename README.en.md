# A Lean 4 formalization of Kourovka 20.11

[中文](README.md) · **English**

In [Problem 20.11 of the Kourovka Notebook](https://arxiv.org/pdf/1401.0300v52#page=161), G. M. Bergman considers free groups $F\le H$ with a finite-rank intermediate subgroup. Let $r$ be the least possible rank of such a subgroup. Do the rank-$r$ overgroups of $F$ in $H$ have a greatest and a least member? Do the join and the intersection of any two of them still have rank $r$?

**All four answers are affirmative.** The minimizers form a nonempty finite sublattice. Both $F$ and $H$ may have infinite rank.

The project verifies the reduction to finitely generated inputs and proves the sharp witness bound below. Known results on free groups enter as [explicit hypotheses](#scope-of-the-formalization).

## Preserving every minimizer

Write $\mathcal C_H(F)$ for the family of minimizers. A finite set $S\subseteq F$ is a witness if $\langle S\rangle$ has the same minimum overgroup rank as $F$ and $\mathcal C_H(\langle S\rangle)=\mathcal C_H(F)$.

The theorem [`sharp`](MinimalRank/Sharp.lean) determines the minimum witness size

$$
w_H(F)=
\begin{cases}
r   & \operatorname{rk} F=r,\\
r+1 & \operatorname{rk} F>r.
\end{cases}
$$

The second case includes infinite rank. If all witnesses must lie in a given noncyclic proper normal subgroup of $F$, the optimal size is always $r+1$.

## Formal statement

[MinimalRank.lean](MinimalRank.lean) starts with the existence of a finitely generated overgroup and gives the minimum rank and all four conclusions.

```lean
theorem of_fg_overgroup (T : FiniteResults H)
    (h : ∃ K : Subgroup H, F ≤ K ∧ Group.FG K) :
    ∃ r, IsMinRank F r ∧ (crit F r).Finite ∧ Stable (crit F r) ∧
      (∃ U, IsGreatest (crit F r) U) ∧ (∃ D, IsLeast (crit F r) D)
```

`IsMinRank F r` asserts both attainment and a lower bound. The definition of `crit F r` uses rank at most $r$. At the minimum this is exactly $\mathcal C_H(F)$. The two fields of `Stable` give closure under join and meet.

| Module | Main results |
| --- | --- |
| [Basic](MinimalRank/Basic.lean) | `atMost_iff_rank` connects finite generating sets to mathlib's `Group.rank`. `exact_rank` proves that each minimizer has rank exactly $r$. |
| [Core](MinimalRank/Core.lean) | `greedy` selects $r$ elements of $F$ detecting the minimum rank. `kourovka_20_11` states the four answers individually and proves finiteness. |
| [Diagonal](MinimalRank/Diagonal.lean) | `infinite_index` proves that $F\cap K$ has infinite index in a noncyclic $F$ whenever a compressed subgroup $K$ misses part of $F$. |
| [Sharp](MinimalRank/Sharp.lean) | `one_more` uses Neumann's lemma to exclude all unwanted candidates at once. `sharp` proves existence and optimality in both cases. |
| [Normal](MinimalRank/Normal.lean) | `normal_transfer` preserves the family on passage to a noncyclic normal subgroup. `restricted_sharp` proves the optimal bound inside a proper such subgroup. |

## Scope of the formalization

Import `MinimalRank.Core` for the original four questions. The two fields of `FiniteResults H` concern only finitely generated inputs.

- `finite` states finiteness of the family of minimizers. Each is an algebraic extension, so the claim follows from [Miasnikov, Ventura and Weil, Proposition 3.7](https://arxiv.org/pdf/math/0610880#page=13).
- `stable` gives closure under join and meet by [Jaikin-Zapirain, Corollary 1.5](https://arxiv.org/pdf/2403.09515v2#page=3).

The sharp bounds additionally use `Diagonal H` and `IsMulTorsionFree H`. The former says $\operatorname{rk}(K\cap g^{-1}Kg)\le 1$ for a compressed subgroup $K$ and $g\notin K$. This follows by taking $K$ itself as the test subgroup in [Jaikin-Zapirain's strong inertia result, Corollary 3.13](https://arxiv.org/pdf/2403.09515v2#page=15). The latter requires injectivity of positive power maps, which follows in a free group by cyclic reduction. The project leaves these free-group facts as parameters. Neumann's coset-covering lemma comes from mathlib.

## Verification

The project pins Lean 4.19.0 and mathlib v4.19.0. With elan installed, run these commands from the project root.

```sh
lake exe cache get Mathlib.GroupTheory.Rank Mathlib.GroupTheory.CosetCover Mathlib.GroupTheory.SpecificGroups.Cyclic Mathlib.Algebra.Group.Torsion
lake --wfail build
lake env lean Statement.lean
lake env lean --run Audit.lean
```

[Statement.lean](Statement.lean) prints definitions, theorem statements and axiom dependencies. [Audit.lean](Audit.lean) replays 76 logical declarations from 6 modules in a fresh environment containing only external dependencies. It skips 3 compiler helpers and rejects project axioms. The 11 named theorems depend only on `propext`, `Classical.choice` and `Quot.sound` as kernel axioms. The mathematical hypotheses above appear in the theorem parameters.

OpenAI Codex assisted with the proofs and Lean formalization.
