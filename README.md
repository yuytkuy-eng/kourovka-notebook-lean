# Kourovka Notebook · Lean 4

**中文** · [English](README.en.md)

这里收录了 [《Kourovka Notebook》](https://arxiv.org/abs/1401.0300) 中七道群论问题的 Lean 4 形式化。点击题号可阅读原题、证明思路和复核步骤，点击模块名可查看 Lean 源码。

| 题号 | 主要结果 | Lean 模块 |
| --- | --- | --- |
| [7.41](problems/7.41/README.md) | 用 $p$ 进主同余子群构造属于 SI 但不属于 SN 的线性群。 | [`Chief741`](problems/7.41/Chief741.lean) |
| [19.26](problems/19.26/README.md) | 证明 Hamidoune 不等式对任意群中的有限子集成立。 | [`Hamidoune`](problems/19.26/Hamidoune.lean) |
| [20.8](problems/20.8/README.md) | 构造两个不同的自由群嵌入，二者都逐点固定给定子群。 | [`Equalizer`](problems/20.8/Equalizer.lean) |
| [20.11](problems/20.11/README.md) | 将最小秩中间群的四问归约到有限生成情形，并证明见证大小的最优界。 | [`MinimalRank`](problems/20.11/MinimalRank.lean) |
| [20.15](problems/20.15/README.md) | 在大小为 $\kappa$ 的无限集上构造剩余有限置换群，证明它嵌入有限群直积至少需要 $2^\kappa$ 个因子。 | [`Bergman`](problems/20.15/Bergman.lean) |
| [21.98](problems/21.98/README.md) | 若多线性换位子词的词值可被有限个循环子群覆盖，则词子群模去某个有限正规子群后为循环群。 | [`Kourovka`](problems/21.98/Kourovka.lean) |
| [21.107](problems/21.107/README.md) | 在整数加法群上构造反例，并刻画哪些可数群能承载这样的拓扑。 | [`Protasov`](problems/21.107/Protasov.lean) |

第 20.11 题将已知的自由群结果作为显式假设传入。具体假设见[形式化范围](problems/20.11/README.md#形式化范围)。

## 构建和复核

安装 Git 和 [elan](https://github.com/leanprover/elan) 后，在仓库根目录运行以下命令。七题共用 Lean 4.19.0 和 mathlib v4.19.0。

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

[`KourovkaNotebook.lean`](KourovkaNotebook.lean) 导入全部七个模块。[`Audit.lean`](Audit.lean) 打印各题主定理的类型和公理依赖。

若只复核第 20.8 题，取得依赖缓存后，在根目录运行以下命令。

```sh
lake build Equalizer
lake env lean problems/20.8/Statement.lean
lake env lean --run problems/20.8/Audit.lean
```

也可以进入 `problems/<题号>/`，按该题的说明独立构建。第 7.41 题用 `lake env lean Audit.lean` 检查，其他六题用 `lake env lean --run Audit.lean` 执行内核重放。
