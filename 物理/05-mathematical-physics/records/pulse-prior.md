# 多相时钟的长度与最少翻转数

第 $j=r+qk$ 拍的纵向相位增量为 $a_r+b_r k+cj^2$。控制量为 $s_j\in\{-1,1\}$，所有相位共享二次项系数，截距与一次项系数可逐相位独立选择。量化所有参数后，累积相位为零等价于每一相位行的零阶、一次矩为零，并且各行二次矩之和为零。Lean 用整数参数直接验证累积相位，逐项取单位参数也给出实系数版本。形式化入口为 `refocuses_iff_moments` 与 `refocusing_lengths`。[Lean](../lean/Frontiers/PulseComb.lean)

若记 $P(z)=\sum_j s_jz^j$，相位行的前两个矩消失等价于 $(z^q-1)^2\mid P(z)$。在此前提下，总平方时刻矩消失再给出一个 $(z-1)$ 因子。因此本题也可以在编码理论中检索。此多项式等价关系在文稿中推导，独立脚本按三个因子依次做整系数长除法。[精确核对](../scripts/verify_pulse.py)

`clock_sequence_pulses` 对任意正相数、任意共同拍数证明两种数翻转方式相等：一是把各行按真实时序交织后直接比较相邻符号，二是分开数每轮内部和相邻两轮之间的变化。`eight_round_sequence_optimum` 随后直接对前一种计数给出五次下界和所有取等时序。[Lean 定理](../lean/Frontiers/PulseComb.lean)

| 已核对文献 | 与本题重合之处 |
| --- | --- |
| Marcus 与 Siegel，1987，第 IV、VI 节 | 有理频率处的同时谱零点、交织码和各分量的刻画。[全文](https://cmrr-star.ucsd.edu/static/pubs/codes_spectral_nulls.pdf) |
| Roth、Siegel 与 Vardy，1994，第 II、III 节 | 单频高阶谱零码、长度的整除约束和符号翻转位置。[全文](https://cmrr-star.ucsd.edu/static/pubs/high_order.pdf) |
| Buhler、Golan、Pratt 与 Wagon，2021 | 单点 $q=1$ 的三阶长度谱以及本项目使用的八拍符号种子均有先例。[论文](https://doi.org/10.1090/mcom/3612) |
| Hayes 等，2011 | 数字时钟、Walsh 调制与单量子位动力学解耦的控制背景。[论文](https://doi.org/10.1103/PhysRevA.84.062323) |

查新问题包括 `Littlewood polynomial (x^q-1)^2 (x-1) length spectrum`、`simultaneous spectral nulls interleaving minimum sign changes` 及 `dynamical decoupling periodic drift interleaved moment cancellation minimum switches`。在核对的材料中尚未定位到同时给出一般 $q$ 的奇偶长度谱、八轮对任意 $q$ 仅一对互为反号的最少翻转时序、三相 24 拍的 56 个解的文献。单相八拍最优时序是经典符号串。一般结论是否已作为多频编码定理的推论发表，仍需进一步核查。
