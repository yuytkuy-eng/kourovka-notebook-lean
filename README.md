# Kourovka 20.15 的 Lean 4 证明

**中文** · [English](README.en.md)

G. M. Bergman 在[《Kourovka Notebook》第 20.15 题](https://arxiv.org/pdf/1401.0300v52#page=162)中问，若剩余有限群可以忠实作用在基数为 $\kappa$ 的无限集上，它是否总能嵌入 $\kappa$ 个有限群的直积？

**对每个无限基数，答案都是否定的。** 题中给出的上界 $2^\kappa$ 可以达到。特别地，存在可数集上的置换群，它剩余有限，却至少需要连续统多个有限因子才能嵌入相应直积。

## 主定理

记 $d(G)$ 为忠实置换作用的最小次数，$f(G)$ 为容许 $G$ 嵌入的有限群直积的最少因子数。对无限剩余有限群，三元组 $(d(G), f(G), |G|)=(\kappa,\lambda,\mu)$ 恰好取遍

$$
\aleph_0\leq\kappa\leq\lambda\leq\mu\leq 2^\kappa.
$$

每组参数都可以用幂零类为 2、指数为 3 的群实现，且可以让所有有限因子都等于同一个 27 阶群 $\mathrm{UT}_3(\mathbb F_3)$。最少因子数的下界允许各坐标取任意有限群。

## 核对命题

[Enlarge.lean](Bergman/Enlarge.lean) 中的 `Bergman.triple_spectrum` 同时给出必要性和充分性。

```lean
theorem triple_spectrum (I X Y : Type u) [Infinite I] :
    (∃ G : Type u, ∃ _ : Group G, Degrees G I X ∧ #G = #Y) ↔
      #I ≤ #X ∧ #X ≤ #Y ∧ #Y ≤ 2 ^ #I
```

`#I`、`#X`、`#Y` 分别代表 $\kappa$、$\lambda$、$\mu$。[Degrees](Bergman/Construction.lean) 的四个字段分别给出两种嵌入及其最小性。其中的有限群直积嵌入已经蕴含剩余有限性。[Statement.lean](Statement.lean) 打印定义、定理和公理依赖。

| 定理 | 内容 |
| --- | --- |
| [kourovka_20_15](Bergman.lean) | 对每个无限集给出原题的反例 |
| [sharp](Bergman.lean) | 恰需 $2^\kappa$ 个有限因子 |
| [finite_survivors](Bergman/FiniteImages.lean) | 每个有限商只保留有限多个指定中心元 |
| [spectrum](Bergman/Bounds.lean) | 两个最小基数的分类 |
| [triple_spectrum](Bergman/Enlarge.lean) | 两个最小基数和群大小的完整分类 |
| [triple_realization](Bergman/Enlarge.lean) | 每组三元组都由固定 27 阶群直幂中的二步幂零群实现 |

## 复核

项目固定使用 Lean 4.19.0 和 mathlib v4.19.0。安装 elan 后，在项目根目录运行以下命令。首次运行需要下载缺少的依赖。

```sh
lake exe cache get
lake --wfail build
lake env lean Statement.lean
lake env lean --run Audit.lean
```

[Audit.lean](Audit.lean) 从仅含外部依赖的环境开始，在 Lean 内核中重放了 8 个模块的 180 条逻辑声明，跳过 85 个编译辅助声明。脚本拒绝项目自设公理。核对的 8 个定理仅依赖 `propext`、`Classical.choice` 和 `Quot.sound`。

## 证明路线

1. [Diagram](Bergman/Diagram.lean) 和 [Patterns](Bergman/Patterns.lean) 用一个双线性映射定义群。选取 $\kappa$ 元集的 $\lambda$ 个不同子集作标号，包含每个单点集。给每个标号 $S$ 配一个生成元 $v_S$ 和一个非平凡中心元 $z_S$。
2. [FiniteImages](Bergman/FiniteImages.lean) 证明，只要 $z_S$ 在商中仍非平凡，就可以从 $v_S$ 的像与固定元素的交换关系恢复 $S$。每个有限商只能检测有限多个这样的中心元。
3. [Degrees](Bergman/Degrees.lean) 给出忠实作用。任意有限批标号都可通过有限个位置上的成员关系区分，所以 $\kappa$ 个求和泛函足以分离有限支撑向量。单点标号给出 McKenzie 判据中的元素对，保证作用域至少有 $\kappa$ 个点。
4. [Construction](Bergman/Construction.lean) 和 [Bounds](Bergman/Bounds.lean) 确定两个最小值的范围。[Enlarge](Bergman/Enlarge.lean) 再直乘一个初等阿贝尔群，把群的大小增至 $\mu$，同时保持这两个最小值。

## 题源与相关工作

Bergman 在 [2007 年论文的 Question 9.1](https://math.berkeley.edu/~gbergman/papers/embed_reprt.pdf#page=38) 中提出了更一般的嵌入问题，随后在 [2019 年预印本的 Question 14](https://arxiv.org/pdf/1904.04298v1#page=4) 中单列群的情形。有限子集上的限制方法和 McKenzie 的置换群判据可参见前文的 Proposition 2.1 和 Corollary 5.5。

题目来源为 E. I. Khukhro 和 V. D. Mazurov 编的 [v46 第 149 页](https://arxiv.org/pdf/1401.0300v46#page=149) 与 [v52 第 162 页](https://arxiv.org/pdf/1401.0300v52#page=162)。反例、证明与 Lean 形式化由 OpenAI Codex 协助完成。Lean 检查形式化命题的证明，学术优先权及与原题的对应关系仍需独立核对。
