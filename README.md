# Kourovka 21.107 的 Lean 4 证明

**中文** · [English](README.en.md)

I. V. Protasov 在[《Kourovka Notebook》v46 第 183 页](https://arxiv.org/pdf/1401.0300v46#page=183)问，若可数拓扑群能分割成可数无穷个稠密集，是否必有两两不交的有限集序列，使每个非空开集都与所有充分靠后的项相交？

**答案是否定的。** [整数加法群](Protasov.lean)上就存在这样的反例。更一般地，只要一个可数群有非离散的 Hausdorff 群拓扑，就能在同一个抽象群上另选一种 Hausdorff 群拓扑，使它成为反例。

## 核对命题

[Classification.lean](Protasov/Classification.lean) 中的 `Protasov.classification` 同时处理交换群和非交换群。

```lean
theorem classification (G : Type*) [Group G] [Countable G] :
    (∃ _ : TopologicalSpace G, IsTopologicalGroup G ∧ T2Space G ∧ ¬ DiscreteTopology G) ↔
    (∃ _ : TopologicalSpace G, IsTopologicalGroup G ∧ T2Space G ∧
      (∃ D : ℕ → Set G, (∀ i, Dense (D i) ∧ (D i).Nonempty) ∧
        (Pairwise fun i j => Disjoint (D i) (D j)) ∧ (⋃ i, D i) = univ) ∧
      ∀ F : ℕ → Set G, (∀ n, (F n).Finite) → PointFinite F →
        ∃ U : Set G, IsOpen U ∧ 1 ∈ U ∧ ∀ m : ℕ, ∃ n > m, F n ∩ U = ∅)
```

等价式两侧的拓扑分别量化。右侧的 `PointFinite F` 表示每个点只属于有限多项。给定任意这样的有限集序列，都有一个固定的单位元开邻域与无穷多项不交。两两不交的序列必然点有限。

[Obstruction.lean](Protasov/Obstruction.lean) 定义了 `Expansive` 和 `PointFinite`。[主文件](Protasov.lean) 中的 `every_countable_abelian` 直接处理任意可数无限阿贝尔群。取加法群 $\mathbb Z$ 得到 `integer_counterexample`，再得到原题的否定答案 `kourovka_21_107`。[Statement.lean](Statement.lean) 展开原题中的全部量词供独立核对。

## 复核

项目固定使用 Lean 4.19.0 和 mathlib v4.19.0。安装 elan 后，在仓库根目录运行以下命令。首次运行需要下载缺少的依赖。

```sh
lake exe cache get
lake --wfail build
lake env lean Statement.lean
lake env lean --run Audit.lean
```

[Audit.lean](Audit.lean) 只加载外部依赖，再用 Lean 内核重放本项目的数学声明，并核对四个主定理。本次重放覆盖 10 个模块的 216 个声明，跳过 24 个编译器生成的执行辅助声明。四个定理只依赖 `propext`、`Classical.choice` 和 `Quot.sound`。

## 证明路线

1. [Words](Protasov/Words.lean) 和 [Selection](Protasov/Selection.lean) 递归选择群元素。每一步只需让有限多个连续群词避开指定的有限集。[Tower](Protasov/Tower.lean) 证明，若某个词值已经出现在较早的层，把最后一个变量换成单位元就不改变该值。
2. [Basis](Protasov/Basis.lean) 利用这些群词建立单位元邻域基。把每个群元素在枚举中重复无穷多次，便能在任意深度处理给定的共轭。[Classification](Protasov/Classification.lean) 构造一个权重函数，使每个非空开集出现所有充分大的权重。把自然数分成无穷多个无穷集，再取权重的原像，就得到稠密分割。
3. [Obstruction](Protasov/Obstruction.lean) 把各点映到自然数，每个有界区间只有有限多个原像。给定点有限的有限集序列，抽出子列使各项的下标范围彼此分离。自由超滤在偶数项下标的并与其补集之间选择一方，得到一个漏掉另一方所有项的邻域。
4. 阿贝尔群另有直接构造。[Levels](Protasov/Levels.lean)、[Sums](Protasov/Sums.lean) 和 [Topology](Protasov/Topology.lean) 使用受限整数系数的有限和。允许非零系数乘以群元素后为零，因此也能处理有挠元的群。

## 相关工作

Codex gpt-6-astra、M. Kinyon 和 J. Urban 的 [Results on problems from the Kourovka Notebook，第 4 版，第 3.44 节](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/09/kourovka-mathematics.pdf#page=60) 已给出可数布尔群反例，并使用了最高坐标与自由超滤的子列论证。本仓库给出上述可数群分类与阿贝尔群直接构造的 Lean 证明。证明和代码在 AI 辅助下完成。本文不主张原题的解答优先权。
