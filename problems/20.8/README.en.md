# A Lean 4 counterexample to Kourovka 20.8

[中文](README.md) · **English**

In [Problem 20.8](https://arxiv.org/pdf/1401.0300v52#page=160), G. M. Bergman considers finite-rank free groups $K < H < F$ with $\operatorname{rk}H < \operatorname{rk}K$ and $\operatorname{rk}L \ge \operatorname{rk}K$ whenever $K \le L < H$. Must inclusion be the only homomorphism $H \to F$ fixing $K$ pointwise?

**No.** [`Equalizer.kourovka_20_8`](Equalizer.lean) gives two distinct embeddings. It verifies every hypothesis for concrete subgroups of the same free group. There are no unproved mathematical hypotheses in the theorem.

## The example

In $F=F(a,b)$ put

$$
x=(a^{-1}b)^2,\qquad y=(a^{-2}b^2)^2,\qquad
H=\langle a,x,y\rangle,\qquad K=\langle x,y,axa^{-1},a^2ya^{-2}\rangle.
$$

The embeddings come from the rank-three case of [J. Lei and T. Zhang, Proposition 3.3 and Construction 4.1](https://arxiv.org/pdf/2604.24502v2#page=9). The second embedding sends $a$ to $b$ and fixes $x,y$. It fixes all of $K$. The ranks of $F,H,K$ are $2,3,4$ respectively.

To prove the intermediate rank condition, take $K\le L<H$. Then $a\notin L$. Edge labels on cosets yield sixteen distinct homomorphisms $L\to C_2$. We can recover three independent bits from the values at $x,y,axa^{-1}$. We recover the fourth from $a^2$ if $a^2\in L$ and from $a^2ya^{-2}$ otherwise. Three generators would allow at most eight homomorphisms.

## Reading the code

The target words $x,y$ above are `u,v` in Lean. The source group `D` has abstract basis `t,x,y`. The maps `g` and `h` send `t` to `a` and `b` respectively and agree on the other two generators. We set `H` to the range of `g` and `K` to the image under `g` of the four-generator subgroup `A` of `D`.

| File | Role |
| --- | --- |
| [Base](Equalizer/Base.lean) | Define the maps and prove agreement on `A`. |
| [Embedding](Equalizer/Embedding.lean) | Recover words with a six-state labelled action and prove injectivity and $b\notin H$. |
| [Rank](Equalizer/Rank.lean) | Bound rank by counting homomorphisms to the group of order two. |
| [Cosets](Equalizer/Cosets.lean) | Read words from right to left on left cosets to construct characters. |
| [Overgroups](Equalizer/Overgroups.lean) | Separate sixteen characters and compute the rank of `A`. |
| [Equalizer](Equalizer.lean) | Transfer the bound to the concrete subgroups and assemble the theorem. |

`generator_bound` bounds every finite generating set for any $K\le L<H$. It makes no finite-generation assumption. For finitely generated $L$, `intermediate_rank` gives the bound in terms of `Group.rank`.

## Reproduction

Install Git and [elan](https://github.com/leanprover/elan). Run these commands in the directory containing `lakefile.toml`. Initial setup downloads the pinned dependencies.

```sh
lake exe cache get
lake --wfail build
lake env lean Statement.lean
lake env lean --run Audit.lean
```

The project pins Lean 4.19.0 and mathlib v4.19.0. [Statement](Statement.lean) prints definitions, types and axiom dependencies. [Audit](Audit.lean) starts with just the external imports and replays 131 logical declarations from six project modules through the kernel. It excludes compiler helpers and checks that the main theorem and thirteen supporting theorems use only `propext`, `Classical.choice` and `Quot.sound`.

Lean covers all of Theorem 1, which suffices to answer Problem 20.8. The paper gives separate proofs for the parameter family, intersection, classification of homomorphisms and minimal ranks.
