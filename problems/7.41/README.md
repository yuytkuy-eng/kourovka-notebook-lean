# Chief741

**中文** · [English](README.en.md)

Shifan Yu 的 *Chief and composition factors of p-adic congruence subgroups* 在 Lean 4 中的形式化。对任意素数 p 和正整数 n，研究主同余子群

$$P_n(p)=\ker\bigl(\mathrm{SL}_2(\mathbb Z_p)\longrightarrow\mathrm{SL}_2(\mathbb Z/p^n\mathbb Z)\bigr).$$

主定理包含 p = 2。子群和同态均按抽象群处理。SU(2) 采用单位 Hamilton 四元数群模型。

## 主要结论

[Chief741.lean](Chief741.lean) 是统一入口。下面的声明均在 `Chief741` 命名空间。定理 A、定理 B 和问题 7.41 的结论均已证明，无需额外的局部存在性或代数性假设。

| 原文 | Lean 声明 | 内容 |
| --- | --- | --- |
| 定理 A | [`theoremA`](Chief741/Results.lean) | 合并以下三项结论 |
| A(i) | [`theoremA_i`](Chief741/Chief.lean) | 每个主因子的阶为 p |
| A(ii) | [`theoremA_ii`](Chief741/Padic.lean) | 每个 serial 子群的每个有限商都幂零 |
| A(iii) | [`theoremA_iii`](Chief741/Results.lean) | 某个可数 serial 子群有可数无限、非阿贝尔、绝对单的商 |
| 定理 B | [`theoremB_explicit`](Chief741/Kourovka.lean) | 给出 r 个元素及其最小 serial 子群，证明该子群可数、同态取值满射及单射同态的取值稠密 |
| 问题 7.41 | [`kourovka741`](Chief741/Kourovka.lean) | 给出 ℚₚ 上的忠实二维线性表示，并证明 Pₙ 属于 SI 且不属于 SN |
| 备注 6.2 | [`serial_cyclic`、`cyclic_quotients`](Chief741/Cyclic.lean) | 循环子群是 serial 子群，所给上三角幺幂元生成的子群有任意正整数阶的循环商 |

相关定义见 [Serial](Chief741/Serial.lean)、[Chief](Chief741/Chief.lean)、[Simple](Chief741/Simple.lean)、[Transfer](Chief741/Transfer.lean) 和 [Classes](Chief741/Classes.lean)。`theoremB` 使用原文的最小 serial 子群构造 `T`，`theoremB_explicit` 把最小性直接写进结论。代码也允许 r = 0。

## 复核

项目将 Lean 与 mathlib 固定在 v4.19.0。安装 elan 和 Git 后，在仓库根目录执行

```sh
lake update
lake exe cache get
lake build
lake env lean Audit.lean
```

[Audit.lean](Audit.lean) 展示主定理的类型，并对核心证明执行 `#print axioms`。预期输出只涉及 `propext`、`Classical.choice`、`Quot.sound`。文件末尾还检验 p = 2、n = 1 的情形。可单独引用如下。

```lean
import Chief741
open Chief741

example : SI (P 2 1) ∧ ¬ SN (P 2 1) :=
  (kourovka741 2 (n := 1) le_rfl).2
```

## 证明路线

- **第 2 节**　[Hull](Chief741/Hull.lean)、[Serial](Chief741/Serial.lean) 和 [Simple](Chief741/Simple.lean) 证明局部判据、最小 serial 闭包公式及绝对单商构造。[Words](Chief741/Words.lean)、[Finite](Chief741/Finite.lean) 和 [Padic](Chief741/Padic.lean) 处理群字、完备中心过滤、有限商与可数性。
- **第 3 节**　[Model](Chief741/Model.lean)、[Split](Chief741/Split.lean)、[Generic](Chief741/Generic.lean)、[Real](Chief741/Real.lean) 和 [Coordinates](Chief741/Coordinates.lean) 构造分裂表示、代数独立参数和坐标域。[Integral](Chief741/Integral.lean) 验证逆坐标的整性，包括除以 2 的情形。
- **第 4 节**　下文说明替代论证。[Results](Chief741/Results.lean) 中的 `Data.localBranch` 已证明 [Branch](Chief741/Branch.lean) 中定义的局部条件。`Data.finite_odd` 给出每个有限部分的坐标域在参数域上有限且次数为奇数。
- **第 5 节**　[Pieces](Chief741/Pieces.lean)、[PieceFields](Chief741/PieceFields.lean)、[Odd](Chief741/Odd.lean)、[Countable](Chief741/Countable.lean) 和 [Consequences](Chief741/Consequences.lean) 处理有限生成子群、奇次扩张、相容实嵌入及坐标域的可数性。[Transfer](Chief741/Transfer.lean) 用紧性从稠密性推出满射。
- **第 6 节**　[Elementary](Chief741/Elementary.lean)、[Root](Chief741/Root.lean) 和 [Open](Chief741/Open.lean) 用初等矩阵及交换子计算证明引理 6.1，避开 p 进逆函数定理。[Pair](Chief741/Pair.lean) 验证单位四元数中的显式生成元及其完美性关系。

### 第 4 节的替代论证

形式化直接证明原文引理 4.1–4.2 在后文需要的坐标域结论。没有单独构造原文的多元形式幂级数 Φ 或证明它的解析收敛性。

1. [Contraction](Chief741/Contraction.lean) 和 [RealPath](Chief741/RealPath.lean) 在单位四元数群中给出统一的收缩估计。取趋于零的非零实数 h 和趋向代数独立向量 u 的向量 v，使每个参数组 hv 也代数独立。对相应的实解取收敛子列。
2. [WordRing](Chief741/WordRing.lean) 和 [Joint](Chief741/Joint.lean) 把 p 进解与这列实解放入同一个有限生成的整系数坐标环 B。模掉参数生成的理想 I 后，常量和所有字方程的解都变成单位元。因而 B/I 由整数生成。
3. [Unramified](Chief741/Unramified.lean) 用中山引理消去参数域上的导子，进而由形式非分歧性得到有限次扩张。[Rigidity](Chief741/Rigidity.lean) 证明相应素理想的唯一性。
4. [Ray](Chief741/Ray.lean) 在 p 进分量取 h = p。实值若沿子列为零，代数独立性迫使对应元素能反复被 h 整除，其 p 进值便为零。利用素理想的唯一性和诺特性，得到两边的关系理想最终相同。
5. [Compare](Chief741/Compare.lean)、[Generate](Chief741/Generate.lean) 和 [Local](Chief741/Local.lean) 将上述比较延拓到分式域，得到实际坐标域的实嵌入。小参数下的唯一性与复共轭配对随后给出奇次性。
