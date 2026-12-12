# Chief741

用 Lean 4 形式化 *Chief and composition factors of p-adic congruence subgroups* 的证明。工作对象是 `P p n`，即矩阵群 SL₂(ℤₚ) 模 pⁿ 约化的核。群同态不要求连续，p = 2 也在范围内。SU(2) 用单位 Hamilton 四元数群表示。

## 证明状态

| 原文结论 | Lean 入口 | 状态 |
| --- | --- | --- |
| 定理 A(i)，每个主因子的阶为 p | `theoremA_i` | 已证 |
| 定理 A(ii)，每个 serial 子群的有限商都幂零 | `theoremA_ii` | 已证 |
| 定理 B，最小 serial 子群的可数性、取值满射及单射像稠密性 | `B_of_branch` | 依赖下述局部条件 |
| 定理 A(iii)，可数无限非阿贝尔绝对单商的存在性 | `Aiii_of_B`、`Aiii_of_branch` | 已证由定理 B 的二元情形推出 |
| 备注 6.2，循环子群及其有限循环商 | `serial_cyclic`、`cyclic_quotients` | 已证 |

尚未完成全文的无条件形式化。第 4 节的剩余输入在 [Branch.lean](Chief741/Branch.lean) 中显式写作 `Data.LocalBranch`。对每个有限生成且由标记元素正规生成的子群 F，需要证明实际的 p 进坐标域 E_F 在参数域上有限次，并能嵌入 ℝ，使参数落在任意指定的零点邻域。给定这两点，`Data.odd_piece` 和 `Data.odd_of_branch` 推出奇数次及其在有向并上的结论。假设作为定理参数保留，公理检查本身不会排除这类前提。

## 模块

- `Hull`、`Serial`、`Simple` 证明 serial 的局部判据、最小闭包公式和绝对单商构造。
- `Words`、`Finite`、`Padic` 处理自由群字、完备中心过滤、有限商和可数性。
- `Elementary`、`Root`、`Open`、`Chief`、`Cyclic` 通过初等矩阵与交换子计算证明开核结论及其应用。
- `Model`、`Split`、`Generic`、`Real`、`Coordinates` 构造四元数模型、分裂表示、代数独立参数及坐标域。
- `Contraction`、`Pieces`、`PieceFields`、`Branch` 处理小参数下的唯一性、有限生成子群与其实表示。
- `Odd`、`Consequences`、`Pair`、`Transfer` 处理奇次扩张、相容实嵌入、紧性和完美子群。

## 本地验证

Lean 和 mathlib 均固定为 v4.19.0。在装有 elan 和 Git 的环境进入仓库，首次构建可运行

```sh
lake update
lake exe cache get
lake build
lake env lean Audit.lean
```

[Chief741.lean](Chief741.lean) 是统一入口。所有声明位于 `Chief741` 命名空间。[Audit.lean](Audit.lean) 对主要定理运行 `#print axioms`。检查定理的前提时也请直接查阅各声明的类型。
