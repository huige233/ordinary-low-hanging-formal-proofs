# 三次漂移时钟专项补审报告

## 结论

在我实际看到的行内，没有发现能改变结论的精确数学错误。翻转计数的语义与“实际时序上 N−1 对相邻采样、起止无额外脉冲”一致。奇相模 12 障碍的推导正确。

需要说明三点：

- 我没有运行 Lean 或 Python，下文的判断都基于阅读源码和手算。
- 材料省略了部分行，这些行未审：CubicClock 96–152、209–354、393–924，CubicSwitchBound 147–240，record 1–12、63–72。
- 依赖省略行的结论未审，包括 `eight_round_lower_bound`、`AtRounds`、`path_bit`、`total_score`、`four_rounds_iff_balanced`。

## Lean 核查（PulseComb）

- **开边界与接缝（L218–220、L358–359）。** `pulses` 只计相邻对，首尾没有额外脉冲。`clockPulses` 由两部分组成：`across` 计相邻相位行的逐位差异，共 (q−1)·n 个比较；接缝计末行与首行 tail 的差异，`mismatches` 截短到 n−1 个比较。两者合计 qn−1=N−1。q=1 时 `across=0`，只剩行内相邻比较，正确。
- **`clock_sequence_pulses`（L546–576）。** 我手推了等式链：`pulses_round`（L493）、`across_round`（L502）、`last_channel_tail`（L516）、`round_seam`（L532）与归纳假设拼合后恰好闭合。等长假设 `sizes` 是必需的，否则 L477 的 `filterMap head?` 会静默丢掉空行。
- **空行（L522–528、L551–553）。** `across_empty` 只依赖 `mismatches [] _ = 0`，lastChannel 为 []，空情形合计 0，正确。
- **`profile_iff`（L296–313）。** 用 `extend 1 0` 分别取出该行的 mass 与 first，再用 `extend 0 bias` 平移到尾部。逻辑正确，模型对应“截距、一次漂移逐相位独立”。
- **相数下界。** PulseComb 的 `length_spectrum` 在 blocks=1 时用曲率 ≡4·rows (mod 8)（L94–104）导出 channels 为偶数，正确。CubicClock 的 `four_necessity`（L199）依赖未提供的引理。

## 接缝复算

- **原始八拍 T=`+--+-++-`，各相位同行（PulseComb `eight_round_attainment`）。**
  - 末行 T：`+ - - + - + + -`
  - 首行 tail：`- - + - + + -`
  - 差异位于 k=0,2,3,4,6，共 5 次，与 L460 一致。
- **偶相构造 T^{q/2}(−T)^{q/2}。**
  - 末行 −T：`- + + - + - - +`
  - 首行 tail：`- - + - + + -`
  - 差异位于 k=1,5，共 2 次。加上行内 T→−T 的 8 次，合计 10，与 record L41 一致。
- **奇相 n≥1 构造。** 相邻行差异为 4+4+4+4=16，接缝 mismatches(−T, T.tail)=2，合计 18。n=0 时 u,v,u 为 8+4=12，与 `odd_rows_switches` 一致。
- **表 L56 第二解。** 相间差异 4+4，接缝 6，合计 14，与表一致。

## 模 12 余数（CubicClock L153–197，record L29）

- k³−k 被 6 整除，故 ±(k³−k) 模 12 同余。由此 B−M₁ ≡ T(T−1) (mod 12)，其中 T=2b(4b−1)，结果 ≡6b。b=1 时 T=6，30≡6；b=2 时 756≡0。
- 若 q、b 均为奇数，每行有 qB+3rA≡6 (mod 12)，奇数行之和 ≡6，不能为零。record 原文正确，`cubic_residues` 结构与之匹配。
- 三元组数值经手算核对：u 的二、三次矩为 (8, 84)，v 为 (−16, −168)，T 的三次矩为 −48。(m,d) 八组与之相符。

## 范围与表述

1. **实系数**：Lean 只量化整数系数。record L22 关于实系数的推广属于未形式化的标准线性桥接，应注明“非 kernel 所证”。
2. **多项式整除**：L24 的 (z^q−1)²(z−1)² 整除等价，以及 L49 的无限递降，目前是正文论证或省略行内容，本次未能核到 kernel。
3. **Python 范围**：原文写 Python“四次长除…交叉核对”，没有给出 q 的范围。L62 称动态规划“对每个正整数 q 精确”，这是算法正确性的断言，不是已执行的范围。
   - 表中由 Python 给出的数据包括：q=9 的最优值 12，以及计数 96986、621088、4076884、4、30。
   - Lean 只覆盖其中的最优值：q=8 与 q=10 的最小翻转 10，以及 q=11 的最小翻转 18（`eleven_phase_shortest_switches`），且后者依赖未审行。q=8 的 8/2 与四轮公式一致。
   - 建议改写为：“表中计数与 q=9 最优值为 Python 动态规划结果，仅针对所列 q 执行，未经 Lean 证明”。
4. **跨模块私有定义**：CubicSwitchBound L078–086 展开 `clockPulses` 后，要与 PulseComb 的私有 `across`/`lastChannel` 做定义等同。我未编译，存在编译风险，未确认。严重度低。
5. **优先权**：任何“首次”或全球优先权都无法由本次审查确定。
