# A Lean 4 proof of Kourovka 20.15

[中文](README.md) · **English**

G. M. Bergman asks in [Problem 20.15 of the Kourovka Notebook](https://arxiv.org/pdf/1401.0300v52#page=162) whether a residually finite subgroup of the symmetric group on an infinite set of size $\kappa$ must embed in a product of $\kappa$ finite groups.

**The answer is negative for every infinite cardinal.** The upper bound $2^\kappa$ in the question is sharp, even for groups of nilpotency class two and exponent three.

## The theorem

Write $d(G)$ for the smallest cardinality of a faithful permutation domain and $f(G)$ for the least number of factors in a direct product of finite groups admitting an embedding of $G$. The triples $(d(G),f(G),|G|)=(\kappa,\lambda,\mu)$ of infinite residually finite groups are exactly those with

$$
\aleph_0\leq\kappa\leq\lambda\leq\mu\leq 2^\kappa.
$$

For each triple the realizing group embeds in a direct power of the group of upper unitriangular three-by-three matrices over the field of three elements, using $\lambda$ copies. The lower bound permits arbitrary, possibly different, finite groups.

## Formal statement

[Enlarge.lean](Bergman/Enlarge.lean) states both directions in `Bergman.triple_spectrum`.

```lean
theorem triple_spectrum (I X Y : Type u) [Infinite I] :
    (∃ G : Type u, ∃ _ : Group G, Degrees G I X ∧ #G = #Y) ↔
      #I ≤ #X ∧ #X ≤ #Y ∧ #Y ≤ 2 ^ #I
```

Here `#I`, `#X` and `#Y` stand for $\kappa$, $\lambda$ and $\mu$. The four fields of [Degrees](Bergman/Construction.lean) give the two embeddings and the two minimality assertions. The product embedding already implies residual finiteness. [Statement.lean](Statement.lean) prints the definitions, statements and axiom dependencies.

| Theorem | Content |
| --- | --- |
| [kourovka_20_15](Bergman.lean) | Negative answer on every infinite permutation domain |
| [sharp](Bergman.lean) | Sharp lower bound of $2^\kappa$ finite factors |
| [finite_survivors](Bergman/FiniteImages.lean) | Finiteness of the detected central labels |
| [spectrum](Bergman/Bounds.lean) | Classification of both minima |
| [triple_spectrum](Bergman/Enlarge.lean) | Classification including the cardinality of the group |
| [triple_realization](Bergman/Enlarge.lean) | Class-two, exponent-three realization inside a power of a fixed group of order 27 |

## Verification

The project pins Lean 4.19.0 and mathlib v4.19.0. With elan installed, run the following commands at the project root. The first run needs network access to fetch missing dependencies.

```sh
lake exe cache get
lake --wfail build
lake env lean Statement.lean
lake env lean --run Audit.lean
```

[Audit.lean](Audit.lean) replays the logical declarations in the Lean kernel, starting with only external dependencies. The run replayed 180 declarations across 8 modules, excluding 85 compiler helpers. The script rejects project axioms. All eight theorems checked depend only on `propext`, `Classical.choice` and `Quot.sound`.

## Proof outline

1. [Diagram](Bergman/Diagram.lean) and [Patterns](Bergman/Patterns.lean) define the group using a bilinear map. Choose $\lambda$ distinct subsets of a set of size $\kappa$ as labels, including all singletons. Each label $S$ has a generator $v_S$ and a nonidentity central element $z_S$.
2. [FiniteImages](Bergman/FiniteImages.lean) shows that whenever $z_S$ survives in a quotient, the commutation relations of the image of $v_S$ with a fixed family recover $S$. A finite image can detect only finitely many of these central elements.
3. [Degrees](Bergman/Degrees.lean) constructs a faithful action. Finite restrictions distinguish any finite set of labels, so $\kappa$ linear functionals suffice to separate finitely supported vectors. The singleton labels give the pairs in McKenzie's criterion, forcing the degree to be at least $\kappa$.
4. [Construction](Bergman/Construction.lean) and [Bounds](Bergman/Bounds.lean) determine the range of the two minima. [Enlarge](Bergman/Enlarge.lean) adds an elementary abelian direct factor to raise the group cardinality to $\mu$ while preserving both minima.

## Background

Bergman posed a more general embedding problem in [Question 9.1 of his 2007 paper](https://math.berkeley.edu/~gbergman/papers/embed_reprt.pdf#page=38) and singled out groups in [Question 14 of the 2019 preprint](https://arxiv.org/pdf/1904.04298v1#page=4). See also Proposition 2.1 and Corollary 5.5 of the 2007 paper for the finite restriction argument and McKenzie's permutation group criterion.

The question appears in E. I. Khukhro and V. D. Mazurov (eds.), *The Kourovka Notebook*, [v46, p. 149](https://arxiv.org/pdf/1401.0300v46#page=149) and [v52, p. 162](https://arxiv.org/pdf/1401.0300v52#page=162). OpenAI Codex assisted with the construction, proofs and Lean formalization. Priority and the correspondence between the formal statement and the printed question warrant independent review.
