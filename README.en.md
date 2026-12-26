# Kourovka Notebook in Lean 4

[中文](README.md) · **English**

This repository collects Lean 4 formalizations of seven group theory problems from the [Kourovka Notebook](https://arxiv.org/abs/1401.0300). Follow a problem number for the statement, proof guide and verification steps, or a module name for the Lean source.

| Problem | Main result | Lean module |
| --- | --- | --- |
| [7.41](problems/7.41/README.en.md) | Principal $p$-adic congruence subgroups give linear SI-groups outside SN. | [`Chief741`](problems/7.41/Chief741.lean) |
| [19.26](problems/19.26/README.en.md) | Hamidoune’s inequality holds for finite subsets of arbitrary groups. | [`Hamidoune`](problems/19.26/Hamidoune.lean) |
| [20.8](problems/20.8/README.en.md) | Two distinct embeddings of a free group fix the given subgroup pointwise. | [`Equalizer`](problems/20.8/Equalizer.lean) |
| [20.11](problems/20.11/README.en.md) | The four questions on minimum-rank overgroups reduce to the finitely generated case. The witness bounds are sharp. | [`MinimalRank`](problems/20.11/MinimalRank.lean) |
| [20.15](problems/20.15/README.en.md) | For every infinite $\kappa$, a residually finite permutation group of degree $\kappa$ can require $2^\kappa$ finite factors in a direct product embedding. | [`Bergman`](problems/20.15/Bergman.lean) |
| [21.98](problems/21.98/README.en.md) | A finite cover of multilinear commutator values by cyclic subgroups forces the verbal subgroup to be finite-by-cyclic. | [`Kourovka`](problems/21.98/Kourovka.lean) |
| [21.107](problems/21.107/README.en.md) | The integers admit a counterexample topology. The proof characterizes all countable groups that admit one. | [`Protasov`](problems/21.107/Protasov.lean) |

Problem 20.11 takes known results on free groups as explicit hypotheses. See the [scope of the formalization](problems/20.11/README.en.md#scope-of-the-formalization).

## Build and verify

Install Git and [elan](https://github.com/leanprover/elan), then run these commands from the repository root. All seven projects share Lean 4.19.0 and mathlib v4.19.0.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

[`KourovkaNotebook.lean`](KourovkaNotebook.lean) imports all seven modules. [`Audit.lean`](Audit.lean) prints the type and axiom dependencies of each main theorem.

To check just Problem 20.8 after fetching the cache, run these commands from the root.

```sh
lake build Equalizer
lake env lean problems/20.8/Statement.lean
lake env lean --run problems/20.8/Audit.lean
```

Each `problems/<number>/` directory also builds independently using its own instructions. Inside the directory, use `lake env lean Audit.lean` for Problem 7.41. The other six use `lake env lean --run Audit.lean` for kernel replay.
