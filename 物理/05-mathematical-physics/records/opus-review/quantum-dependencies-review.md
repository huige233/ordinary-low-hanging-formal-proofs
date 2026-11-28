# 审查报告：Quantum.lean 基础模块与七位置展开（提交 cadb024）

## 结论

在所给源码范围内，本次没有发现能改变结论的精确数学错误。局部矩阵元、`cycle_expansion` 和 `seven_expansion` 的消项逻辑都成立。剩余差距是尚未形式化的标准桥接（希尔伯特空间与 Schmidt 秩）。WernerSeven.lean 第106–333行（`nullvector_compensation`、`borderMatrix` 等）以及 SevenThreshold.lean 未提供，本次没有审查。

## 逐项核对

**1. 局部矩阵元。** `localEntry`（Quantum 22–24）给出 2δ − δ_{ij}δ_{mn}，即 ⟨ij|W|mn⟩，其中 W = 2I − |Ω⟩⟨Ω|。

**2. 坐标类型。** `site`（18–20）分两种：
- 对齐坐标映射为 (labels row, labels column)，允许重复标签。重复处中心–中心元与边对角元都等于 2 − 1 = 1。
- 固定坐标与格点无关，恒为 (r, c) 且 r ≠ c，局部元恒为 2，累积为 `blockScale` = 2^f。

`entry`（26–27）按坐标逐项连乘，这正是张量积矩阵元公式。

**3. 虚部。** `dot` = Re(x̄y)。`quadratic`（125–130）写成"对角项 + 2·Σ entry·Re"。这一写法成立的前提是 `entry` 为实对称（`entry_symmetric`，47），交叉项 x̄y + ȳx = 2Re(x̄y)，因此虚部在 Q 中正确抵消。

**4. `cycle_expansion`（161–173）的消项。**
- 中心–边：用 `center_edge_zero` 消去。局部元非零要求 y = z，而 Separated 给出某个对齐坐标上 y ≠ z。
- u–v、v–w：用 `adjacent_edges_zero` 消去。
- u–w：用 `hac` 加 `entry_symmetric` 消去。
- 其余各项由 `center_entry` 与 `edge_entry` 给出，结论为 2^f·(centerForm + 边能量)。

**5. `seven_expansion`（WernerSeven 53–68）。** 反向边 (2,1) 的各交叉项处理如下：

| 交叉对象 | 所用引理 | 所需分离条件 |
|---|---|---|
| 三个中心 | `ecenter` | 1、2 分离（`sba`） |
| u = (1,2) | `adjacent_edges_zero … sba` | 1、2 分离 |
| v = (2,3)，共享行 | `sharedRow` | 1、3 分离（`flipSep sca`） |
| w = (3,1)，共享列 | `sharedColumn` | 2、3 分离（`sbc`） |

以 `sharedRow` 为例：局部元 ((l₂,l₁),(l₂,l₃)) 的两项都要求 l₁ = l₃，在 1、3 分离的坐标上为零。(2,1) 的对角权重经 `sym` 与 `distance_symmetric` 化为 a。以上与论文第34行一致。

## 可复算小例

取两个对齐坐标，labels₁ = (0,0,1)，labels₂ = (0,1,1)，f = 0。则 d₁₂ = 1，d₂₃ = 1，d₃₁ = 2，三对码字均分离。

- **中心–中心元**：entry((1,1),(2,2)) = (2−1)·(0−1) = −1 = s₁₂。
- **干涉项**：取 A₁ = 1+i，A₂ = 1，dot = 1，干涉项为 2·(−1)·1 = −2。直接计算 −(Ā₁A₂ + Ā₂A₁) = −[(1−i)+(1+i)] = −2，两者一致。
- **对照**：若取 A₁ = i，A₂ = 1，则 Re = 0，干涉项为 0。
- **边权**：entry((1,2),(1,2)) = 1·2 = 2 = 2^{d₁₂}。

## kernel 所证与标准模型的界限

**kernel 精确证明的内容：** 对抽象坐标列表，组合定义的 `quadratic` 等于 2^f·centerForm + `energy`。秩条件以复右核 `IsNull`（`Seven.rankAtMostTwo`）表述，标量取任意满足所给类型类的有序域。

**未形式化的标准桥接：**
- 构造 W^{⊗m} 与态 |C⟩，并证明 ⟨C|W^{⊗m}|C⟩ 等于 `quadratic`；
- 码字两两不同推出行、列码字正交，从而 Schmidt 秩等于 3×3 块的秩；
- 秩 ≤ 2 等价于存在非零右核（需 R[i] 为域）；
- ℝ 满足 `OrderComplete` 与 `HasSquareRoots` 的实例化。

**建议修改的表述：** 论文第73行"取通常实数即适用于复振幅"应改为："kernel 证明对满足所列类型类的有序域成立；推广到 ℝ 及希尔伯特空间算子的对应属标准桥接，尚未形式化。"

**适用范围：** 仅限七个指定位置、对齐坐标与固定坐标两类码字嵌入。部分对齐或其他嵌入方式不在范围内。全球优先权不能由本次审查确定。
