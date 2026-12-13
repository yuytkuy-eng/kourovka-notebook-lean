# Chief741

[中文](README.md) · **English**

This repository formalizes the main results of Shifan Yu’s *Chief and composition factors of p-adic congruence subgroups* in Lean 4.

**Does every linear SI-group belong to SN?** The answer to Problem 7.41 of the *Kourovka Notebook* is **no**. For every prime $p$ and every integer $n \ge 1$, the principal congruence subgroup

$$
P_n(p) = \ker\bigl(\mathrm{SL}_2(\mathbb{Z}_p) \longrightarrow
\mathrm{SL}_2(\mathbb{Z}/p^n\mathbb{Z})\bigr)
$$

is a counterexample. Every chief factor of $P_n(p)$ has order $p$, yet the group has a countably infinite, nonabelian composition factor. The result includes $p = 2$. We work with abstract groups, so subgroups need not be closed and homomorphisms need not be continuous.

## Main results

Import [Chief741.lean](Chief741.lean) to access all declarations in the `Chief741` namespace. [`theoremA`](Chief741/Results.lean) combines the first three statements below.

| Paper | Lean declaration | Statement |
| --- | --- | --- |
| Theorem A(i) | [`theoremA_i`](Chief741/Chief.lean) | Every chief factor of $P_n(p)$ has order $p$. |
| Theorem A(ii) | [`theoremA_ii`](Chief741/Padic.lean) | Every finite quotient of every serial subgroup of $P_n(p)$ is nilpotent. |
| Theorem A(iii) | [`theoremA_iii`](Chief741/Results.lean) | Some countable serial subgroup has a countably infinite, nonabelian, absolutely simple quotient. |
| Theorem B | [`theoremB_explicit`](Chief741/Kourovka.lean) | For a suitable tuple with countable serial hull, the evaluation map to $\mathrm{SU}(2)^r$ is surjective. Injective homomorphisms give a dense image. |
| Problem 7.41 | [`kourovka741`](Chief741/Kourovka.lean) | $P_n(p)$ admits a faithful two-dimensional representation over $\mathbb{Q}_p$ and belongs to $\mathrm{SI}\setminus\mathrm{SN}$. |
| Remark 6.2 | [`serial_cyclic`, `cyclic_quotients`](Chief741/Cyclic.lean) | Every cyclic subgroup is serial. The upper unipotent matrix with upper-right entry $p^n$ generates a subgroup with cyclic quotients of every positive finite order. |

### Terminology

A subgroup $H$ of $G$ is [serial](Chief741/Serial.lean) if there is a chain of subgroups from $H$ to $G$ with two properties. The chain is closed under unions and intersections of nonempty subchains, and each member is normal in its immediate successor whenever one exists. The **serial hull** of a tuple is the least serial subgroup containing it.

A [chief factor](Chief741/Chief.lean) is a section $A/B$ between consecutive normal subgroups of the ambient group. A **composition factor** is an [absolutely simple](Chief741/Simple.lean) quotient of a serial subgroup. A group is absolutely simple if it is nontrivial and has no proper nontrivial serial subgroup. The classes [SI and SN](Chief741/Classes.lean) require all chief factors and all composition factors, respectively, to be abelian.

### The evaluation map in Theorem B

For each $r$, one can choose $h_1,\ldots,h_r$ in $P_n(p)$ whose serial hull $T$ is countable and for which the map

$$
\operatorname{Hom}(T,\mathrm{SU}(2)) \longrightarrow \mathrm{SU}(2)^r,
\qquad \varphi \longmapsto (\varphi(h_1),\ldots,\varphi(h_r))
$$

is surjective. Its restriction to injective homomorphisms has dense image. Lean models $\mathrm{SU}(2)$ by the group of [unit Hamilton quaternions](Chief741/Pair.lean). [`theoremB`](Chief741/Results.lean) uses the [construction of `T`](Chief741/Transfer.lean), while `theoremB_explicit` states its minimality directly. Both declarations also cover the empty tuple.

## Build and verify

The [Lean toolchain](lean-toolchain) and [mathlib dependency](lakefile.toml) are pinned to v4.19.0. With elan and Git installed, run these commands from the repository root.

```sh
lake update
lake exe cache get
lake build
lake env lean Audit.lean
```

[Audit.lean](Audit.lean) displays the main theorem statements and runs `#print axioms` on 28 declarations. The only axioms reported are `propext`, `Classical.choice`, and `Quot.sound`. The file ends with this example for $p = 2$ and $n = 1$.

```lean
import Chief741
open Chief741

example : SI (P 2 1) ∧ ¬ SN (P 2 1) :=
  (kourovka741 2 (n := 1) le_rfl).2
```

## Guide to the proof

- **Section 2.** [Hull](Chief741/Hull.lean), [Serial](Chief741/Serial.lean), and [Simple](Chief741/Simple.lean) establish the local criterion for seriality, the serial hull formula, and the construction of an absolutely simple quotient. [Words](Chief741/Words.lean), [Finite](Chief741/Finite.lean), and [Padic](Chief741/Padic.lean) use word equations and a complete central filtration to prove nilpotence of finite quotients and countability of the hull.
- **Section 3.** [Model](Chief741/Model.lean), [Split](Chief741/Split.lean), [Generic](Chief741/Generic.lean), [Real](Chief741/Real.lean), and [Coordinates](Chief741/Coordinates.lean) construct the quaternion algebra, its splitting over $\mathbb{Q}_p$, algebraically independent parameters, and the coordinate field. [Integral](Chief741/Integral.lean) handles division by $2$ when recovering integral quaternion coordinates.
- **Section 4.** [`Data.localBranch`](Chief741/Results.lean) proves the [local specialization statement](Chief741/Branch.lean) using the argument below. [`Data.finite_odd`](Chief741/Results.lean) shows that the coordinate field of each finitely generated piece has finite odd degree over the parameter field.
- **Section 5.** [Pieces](Chief741/Pieces.lean), [PieceFields](Chief741/PieceFields.lean), [Odd](Chief741/Odd.lean), [Countable](Chief741/Countable.lean), and [Consequences](Chief741/Consequences.lean) construct compatible real embeddings and prove countability of the coordinate field. [Transfer](Chief741/Transfer.lean) uses compactness to deduce surjectivity from density.
- **Section 6.** [Elementary](Chief741/Elementary.lean), [Root](Chief741/Root.lean), and [Open](Chief741/Open.lean) prove Lemma 6.1 by elementary matrix and commutator calculations. [Pair](Chief741/Pair.lean) exhibits two unit quaternions that generate a nontrivial perfect subgroup. Applying Theorem B to this pair yields the quotient in Theorem A(iii).

### Alternative argument for Section 4

The formalization proves the coordinate field conclusions needed from Lemmas 4.1 and 4.2 directly. It does not separately construct the paper’s multivariate formal power series $\Phi$ or prove its analytic convergence.

1. [Contraction](Chief741/Contraction.lean) and [RealPath](Chief741/RealPath.lean) give a uniform contraction estimate for word equations on unit quaternions. Choose real parameter tuples $h_k v_k$ with $h_k \ne 0$, $h_k \to 0$, and $v_k \to u$. Each tuple $h_k v_k$ has algebraically independent coordinates over $\mathbb{Q}$, as does $u$. Pass to a convergent subsequence of real solutions.
2. [WordRing](Chief741/WordRing.lean) and [Joint](Chief741/Joint.lean) place the $p$-adic solution and the sequence of real solutions in a common finitely generated $\mathbb{Z}$-algebra $B$. Modulo the ideal $I$ generated by the parameters, the marked elements and the word solutions all reduce to the identity. Thus the integers generate $B/I$.
3. [Unramified](Chief741/Unramified.lean) uses Nakayama’s lemma to show that every derivation over the parameter field vanishes. Formal unramifiedness then gives finiteness of the field extension. [Rigidity](Chief741/Rigidity.lean) shows that any prime ideal contained in the kernel of evaluation at a generic small point equals that kernel.
4. [Ray](Chief741/Ray.lean) uses a common scale with $p$-adic component $p$ and real components $h_k$. If an element vanishes along a real subsequence, algebraic independence allows repeated division by this scale. Its $p$-adic value is then divisible by every power of $p$ and must vanish. Rigidity and the Noetherian property imply that the two evaluation kernels eventually agree.
5. [Compare](Chief741/Compare.lean), [Generate](Chief741/Generate.lean), and [Local](Chief741/Local.lean) extend the comparison to fraction fields. This gives real embeddings of the actual $p$-adic coordinate field with parameters arbitrarily close to zero. Uniqueness for small parameters leaves exactly one real embedding over the chosen base embedding. Complex conjugation pairs the others, so the degree is odd.
