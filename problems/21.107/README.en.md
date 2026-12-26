# A Lean 4 proof of Kourovka 21.107

[中文](README.md) · **English**

I. V. Protasov asks in [The Kourovka Notebook, v46, page 183](https://arxiv.org/pdf/1401.0300v46#page=183) whether a countable topological group that can be partitioned into countably infinitely many dense sets must have a sequence of pairwise disjoint finite sets meeting every nonempty open set eventually.

**No.** Even the [additive group of integers](Protasov.lean) carries a counterexample topology. More generally, every countable group that has a nondiscrete Hausdorff group topology carries a Hausdorff group topology giving a counterexample.

## Formal statement

The theorem `Protasov.classification` in [Classification.lean](Protasov/Classification.lean) applies to arbitrary countable groups.

```lean
theorem classification (G : Type*) [Group G] [Countable G] :
    (∃ _ : TopologicalSpace G, IsTopologicalGroup G ∧ T2Space G ∧ ¬ DiscreteTopology G) ↔
    (∃ _ : TopologicalSpace G, IsTopologicalGroup G ∧ T2Space G ∧
      (∃ D : ℕ → Set G, (∀ i, Dense (D i) ∧ (D i).Nonempty) ∧
        (Pairwise fun i j => Disjoint (D i) (D j)) ∧ (⋃ i, D i) = univ) ∧
      ∀ F : ℕ → Set G, (∀ n, (F n).Finite) → PointFinite F →
        ∃ U : Set G, IsOpen U ∧ 1 ∈ U ∧ ∀ m : ℕ, ∃ n > m, F n ∩ U = ∅)
```

The two topologies are quantified independently. A sequence is point-finite if each point belongs to only finitely many terms. On the right, each point-finite sequence of finite sets misses one fixed open neighbourhood of the identity infinitely often. Pairwise disjoint sequences are point-finite.

[Obstruction.lean](Protasov/Obstruction.lean) defines `Expansive` and `PointFinite`. In [Protasov.lean](Protasov.lean), `every_countable_abelian` gives a direct construction for every countably infinite abelian group. Its specialization to $\mathbb Z$ yields `integer_counterexample` and hence `kourovka_21_107`. [Statement.lean](Statement.lean) spells out the quantifiers in the negative answer.

## Verification

The project pins Lean 4.19.0 and mathlib v4.19.0. With elan installed, run the following commands at the repository root. The first run requires network access to fetch missing dependencies.

```sh
lake exe cache get
lake --wfail build
lake env lean Statement.lean
lake env lean --run Audit.lean
```

[Audit.lean](Audit.lean) asks the Lean kernel to replay the mathematical declarations in an environment containing only external dependencies. It checks all four theorems. The local run replayed 216 declarations in 10 modules, excluding 24 compiler-generated execution helpers. The four theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

## Proof outline

1. [Words](Protasov/Words.lean) and [Selection](Protasov/Selection.lean) choose group elements recursively. At each stage finitely many continuous word maps must avoid prescribed finite sets. [Tower](Protasov/Tower.lean) shows that substituting the identity for the last variable preserves any value that belongs to an earlier stage.
2. [Basis](Protasov/Basis.lean) uses these words to build an identity neighbourhood base. An enumeration repeating every group element infinitely often provides control of conjugation at arbitrary depth. [Classification](Protasov/Classification.lean) assigns weights so that each nonempty open set realizes all sufficiently large weights. Pulling back a partition of the natural numbers into infinitely many infinite sets gives the dense partition.
3. [Obstruction](Protasov/Obstruction.lean) assigns ranks with finite sublevel sets. From a point-finite sequence of finite sets one can extract a subsequence with separated rank sets. A free ultrafilter selects either the union of the even rank sets or its complement, producing a neighbourhood missed by the terms of the opposite parity.
4. [Levels](Protasov/Levels.lean), [Sums](Protasov/Sums.lean) and [Topology](Protasov/Topology.lean) give an independent abelian construction using finite sums with bounded integer coefficients. Nonzero multiples may vanish, so the argument also covers groups with torsion.

## Related work

Codex gpt-6-astra, M. Kinyon and J. Urban give a Boolean group counterexample in [Results on problems from the Kourovka Notebook, v4, §3.44](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/09/kourovka-mathematics.pdf#page=60). Their argument also uses the largest support coordinate, a subsequence and a free ultrafilter. This repository formalizes the classification and the direct abelian construction described above. The proof and formalization were developed with AI assistance. No priority claim is made for the negative answer.
