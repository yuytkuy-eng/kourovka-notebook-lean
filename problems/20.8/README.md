# Kourovka 20.8 的 Lean 4 证明

**中文** · [English](README.en.md)

G. M. Bergman 在[第 20.8 题](https://arxiv.org/pdf/1401.0300v52#page=160)问，若有限秩自由群 $K < H < F$ 满足 $\operatorname{rk}H < \operatorname{rk}K$，并且每个 $K \le L < H$ 都满足 $\operatorname{rk}L \ge \operatorname{rk}K$，那么逐点固定 $K$ 的同态 $H \to F$ 是否只有包含映射？

**答案是否定的。** [主定理 `Equalizer.kourovka_20_8`](Equalizer.lean) 给出两个不同的单射，验证所有假设，并把 $H,K$ 都实现为同一自由群 $F$ 的子群。主定理没有待外部证明的假设。

## 反例

在 $F=F(a,b)$ 中取

$$
x=(a^{-1}b)^2,\qquad y=(a^{-2}b^2)^2,\qquad
H=\langle a,x,y\rangle,\qquad K=\langle x,y,axa^{-1},a^2ya^{-2}\rangle.
$$

两个嵌入取自 [J. Lei 与 T. Zhang 的命题 3.3 和构造 4.1](https://arxiv.org/pdf/2604.24502v2#page=9) 的秩三情形。包含映射之外，令 $a\mapsto b$，固定 $x,y$。这给出另一个逐点固定 $K$ 的单射。三群 $F,H,K$ 的秩依次为 $2,3,4$。

关键是排除秩小于四的真中间群。在 $K\le L<H$ 时，$a\notin L$。我们在陪集上读边标记，构造 $16$ 个互异的同态 $L\to C_2$。前三个独立取值来自 $x,y,axa^{-1}$。当 $a^2\in L$ 时，第四个取值来自 $a^2$，否则来自 $a^2ya^{-2}$。三个生成元至多允许 $8$ 个这样的同态。

## 对照代码

文中 $x,y$ 在目标群中对应 `u,v`。源群 `D` 有抽象基 `t,x,y`。`g` 和 `h` 分别把 `t` 送到 `a` 和 `b`，并把另两个基元送到 `u,v`。`H` 是 `g` 的像，`K` 是源群中四生成元子群 `A` 在 `g` 下的像。

| 文件 | 核心内容 |
| --- | --- |
| [Base](Equalizer/Base.lean) | 定义两个同态，证明它们在 `A` 上相同 |
| [Embedding](Equalizer/Embedding.lean) | 用六状态带标记的作用恢复原词，证明单射性及 $b\notin H$ |
| [Rank](Equalizer/Rank.lean) | 用二阶循环群值同态的数量给出秩下界 |
| [Cosets](Equalizer/Cosets.lean) | 从左陪集作用构造同态，按从右至左的顺序读词 |
| [Overgroups](Equalizer/Overgroups.lean) | 构造十六个互异同态，计算 `A` 的秩 |
| [Equalizer](Equalizer.lean) | 传回具体子群，证明两个严格包含、三个秩及固定性 |

`generator_bound` 对任意 $K\le L<H$ 的每个有限生成集给出下界，未假设 $L$ 有限生成。`intermediate_rank` 对有限生成的 $L$ 直接给出 `Group.rank` 下界。

## 复现

安装 Git 和 [elan](https://github.com/leanprover/elan)，在含 `lakefile.toml` 的目录依次执行。首次运行需要联网获取锁定的依赖。

```sh
lake exe cache get
lake --wfail build
lake env lean Statement.lean
lake env lean --run Audit.lean
```

项目锁定 Lean 4.19.0 和 mathlib v4.19.0。[Statement](Statement.lean) 打印定义、命题和公理依赖。[Audit](Audit.lean) 以仅含外部依赖的环境为起点，将六个模块中的 131 条逻辑声明交给内核重放，跳过编译器辅助声明。它检查主定理和另十三个定理的公理依赖均限于 `propext`、`Classical.choice`、`Quot.sound`。

**范围**　Lean 证明覆盖题解定理 1，即回答原题所需的全部反例条件。一般参数族、交群、同态个数和秩的最小性在文稿中另行证明。
