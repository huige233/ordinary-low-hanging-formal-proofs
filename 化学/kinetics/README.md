# 四次读数怎样区分两个衰减通道？

**结论。** 已知快通道的速率至少是慢通道的两倍，慢速率 $k$ 在 $[k_0,2k_0]$ 内，两个通道的初始振幅各占总振幅的 25%–75%。当仪器只能在 $0,\Delta,2\Delta,3\Delta$ 读数时，唯一能最大容忍逐点误差的间隔为 $\Delta\simeq 0.7139052152/k_0$。在该间隔下，绝对误差小于最小初始总振幅的 **约 0.09792527%**（精确阈值见下文）时，单指数与任意一个允许的双指数必可区分。达到精确阈值时，存在同时与两个模型相容的四个读数。

例如，$k_0=0.1$ 分钟⁻¹、总衰减振幅至少 1000 个荧光单位时，读数时刻约为 **0、7.13905、14.27810、21.41716 分钟**。可容许的绝对误差阈值约为 **0.97925 个荧光单位**。仪器若只能达到 ±1 单位，这个模型类中的确存在可能混淆的曲线。判别的含义是排除单通道解释；实验若允许第三种机理，也要对它单独建模。

## 实验模型与猜想

读数的真实值取两类模型，背景在四次读数期间保持常数。下式中 $n=0,1,2,3$。

| 假设 | 真实读数与未知量 |
| --- | --- |
| 单指数 | $m_n=C+A s^n$，背景 $C\ge0$，振幅 $A\ge0$，保留比例 $0\le s\le1$，约定 $s^0=1$。 |
| 双指数 | $y_n=B+S[p x^n+(1-p)z^n]$，$B\ge0$，$S\ge S_{\min}>0$，$p\in[1/4,3/4]$，$x=\exp(-k\Delta)$，$z=\exp(-\ell\Delta)$，$k\in[k_0,2k_0]$，$\ell\ge2k$。 |

每次读数误差可以独立取闭区间 $[-\varepsilon,\varepsilon]$ 中的任意值。猜想是，存在唯一的等间隔采样方案最大化这两类四维读数的最坏分离距离，而且最难区分的实验发生在两个不同的参数角点。这里的判据适用于能给出逐次绝对误差上界、可校准 $S_{\min}$ 及速率范围的实验。随机误差的置信度、可能任意接近的两种速率、漂移背景及不等间隔设计另需建模。

## 定理一　从四个读数求精确噪声半径

本节允许任意两个不同的保留比例。设 $y_n=B+P r^n+Q s^n$，其中 $0<s<r<1$，$P,Q>0$。令 $d_i=y_i-y_{i+1}$、$D=d_0d_2-d_1^2$、$T=d_0+2d_1+d_2$。到全部物理单指数的最小最大误差为

$$R=\min_{m}\max_n|y_n-m_n|=\frac{D}{2T}.$$

记 $\delta=2R$、$u=(d_1+d_2)/(d_0+d_1)$。取 $m_n=y_n-(-1)^n R$。三个修正后的降幅为 $d_0-\delta,d_1+\delta,d_2-\delta$，相邻之比都是 $u$。由于 $D=PQ(1-r)(1-s)(r-s)^2>0$，$0<u<1$，$d_0-\delta>0$，这个序列对应振幅 $(d_0-\delta)/(1-u)>0$ 的单指数。其背景相对 $B$ 的增量为

$$\frac{PQ(1+r)(1+s)(r-s)^2}{2(d_0-d_2)}>0.$$

若另一个单指数把四个误差都压到 $R$ 以下，它与上述最优候选在四处的值之差须依次取正、负、正、负号。因此其三个降幅相对候选降幅须依次更大、更小、更大。两条非负等比降幅序列无法满足这三条严格不等式。候选因而实现全局最小。两个假设各允许误差 $\varepsilon$ 时，任意共同观测须满足逐坐标差至多 $2\varepsilon$。在 $\varepsilon=R/2$ 时，两条最接近曲线的逐坐标中点就是共同观测。故每个双指数的精确双边噪声阈值为 $R/2$。

可以用 $(4/5)^n+(1/5)^n$ 检查仪器或软件实现。其四个读数为 $(2,1,17/25,13/25)$，最近单指数为 $81/175+(1331/875)(4/11)^n$。相邻四处残差交错为 $\pm 2/125$。固定一组观测做拟合时用半径 $2/125$，两个假设都允许误差时用半径 $1/125$。

## 定理二　不确定速率与组分下的唯一最优间隔

记 $q=\exp(-k_0\Delta)$。慢通道的真实保留比例 $x$ 恰好遍历 $[q^2,q]$，快通道的真实保留比例满足 $0<z\le x^2$。固定 $x$ 及两个正振幅 $P,Q$，由定理一可得

$$\frac{T}{D}=\frac{1}{(x-z)^2}\left[\frac{(1+x)^2}{Q(1-z)}+\frac{(1+z)^2}{P(1-x)}\right].$$

两个正项都随 $z$ 严格增加。因此最小半径 $D/(4T)$ 恰在 $z=x^2$ 取得，快通道速率可以无上界。以下只需分析这一最难情况。设

$$N(x)=x^2(1-x)^3,\quad A(x)=1+x,\quad B_1(x)=(1+x^2)^2,$$

$$D_1(x)=A(x)+3B_1(x),\qquad D_3(x)=3A(x)+B_1(x).$$

由定理一，给定 $x,p$ 时对称噪声半径除以 $S$ 正好等于

$$F(x,p)=\frac{p(1-p)N(x)}{4[pA(x)+(1-p)B_1(x)]}.$$

归一化后 $S$ 消去，因此最小总振幅取 $S_{\min}$。固定 $x$ 时，$1/F$ 与 $A(x)/(1-p)+B_1(x)/p$ 成比例，是 $p$ 的严格凸函数，其最大值在组分区间端点达到。于是最坏半径为

$$W(x)=\min_p F(x,p)=\frac{3N(x)}{16\max(D_1(x),D_3(x))}.$$

**精确解。** 令 $q_*$ 为以下多项式在 $(0,1)$ 内唯一的根，最优间隔即 $-\log(q_*)/k_0$。

$$4-q^2-13q^3-19q^4-25q^5-22q^6-15q^7-8q^8-3q^9=0.$$

其有理隔离区间是 $0.48972796<q_*<0.48972797$。最优对称噪声阈值为 $\varepsilon_*=S_{\min}W(q_*)$，其中

$$0.00097925269<W(q_*)=W(q_*^2)<0.00097925271.$$

最坏情形同时出现在 $(k,\ell,p)=(k_0,2k_0,1/4)$ 和 $(2k_0,4k_0,3/4)$。在这两点，读数中快、慢通道振幅的相对大小正好相反。

**为什么对全部连续参数成立。** 设 $H_j(x)=N(x)/D_j(x)$。两分支的导数符号由下式决定，导数分子都含有正因子 $x(1-x)^2$。

$$G_1=8-19x-4x^2-18x^3-6x^4-3x^5,\qquad G_3=8-17x-12x^2-6x^3-2x^4-x^5.$$

$G_3$ 严格递减，唯一正根 $x_m\in(0.36018,0.36019)$。$G_3\ge0$ 时，$D_3>D_1$。在 $D_1\ge D_3$ 的其余部分，$G_1<0$。因此连续函数 $W$ 在 $x_m$ 前严格递增，在其后严格递减。它在区间 $[q^2,q]$ 的最小值就是 $\min(W(q^2),W(q))$。当 $q^2<x_m<q$ 时，第一个端点值随 $q$ 严格增加，第二个严格减少。若 $q\le x_m$，两者均增加，若 $q^2\ge x_m$，两者均减少。因此最优点唯一，且必须使两个端点等高。

对 $q\in[0.48,0.49]$，$q$ 处由 $D_1$ 取最大，$q^2$ 处由 $D_3$ 取最大，且 $q^2<x_m<q$。令端点等高，约去正因子得到 $D_3(q^2)-q^2(1+q)^3D_1(q)=0$，即上述九次方程。Z3 除了验证这些符号推导，也直接否定四类精确实数反例：更大的 $q$ 在慢速端点追平最优值、更小的 $q$ 在快速端点追平、最优方案的任意中间速率在两个组分端点之一跌破给定值。检查覆盖所有连续参数和竞争设计。

## 使用和核验

从本目录运行下面的三个命令。`design` 输出时间与容忍误差的工程近似值。`readings` 接收精确小数或分数，不要求读数本身单调，直接求解给定误差盒中是否存在一个物理单指数。排除结果可与双指数校准模型一起用于实验决策。

```sh
python -m pip install z3-solver==4.15.4.0
python design.py design 0.1 1000
python design.py readings 0.015 2 1 0.68 0.52
python verify.py
```

该例的读数判定输出 `single exponential excluded at this absolute error`。验证程序实际返回 **32 个 UNSAT、2 个 SAT**，并对九次和五次多项式各做一次精确实根隔离。最后用代数实数精确比较两端的半径及其有理包围区间。`UNSAT` 表示对应反例无解，`SAT` 是校准样例在闭边界存在拟合或者共同观测。[形式化证书](verify.py) · [原始运行记录](records/verify.txt) · [实验计算器](design.py)

## 先例与结果范围

- Cabello Sánchez、Fernández Torvisco 与 Arias 在 2021 年论文的引理 2 证明了四点平移指数的最佳一致逼近和误差交错。本节定理一是其等间隔正双通道特例，给出了半径和物理背景的显式式子。后来作者亦给出了关键四点方程。[2021 年论文，引理 2](https://doi.org/10.3390/math9080862) · [四点方程 (12)](https://arxiv.org/abs/2304.02686)
- Biedermann、Dette 与 Pepelyshev 已系统研究指数回归模型的稳健辨别设计。Dette 与 Titoff 也比较过单指数和双指数的统计辨别方案。本题解的是四个等间隔读数、逐点绝对误差和上述连续参数盒下的确定性最坏情形，给出精确多项式、两个达到界限的参数角点和可执行证书。此检索支持研究背景，尚不能确定这一具体特例的文献优先权。[2007 年论文](https://doi.org/10.1016/j.jspi.2006.03.015) · [2009 年论文](https://doi.org/10.1214/08-AOS635)

## English abstract

Four uniformly spaced measurements must discriminate a single exponential with unknown nonnegative offset and amplitude from two positive decay channels. The faster rate is at least twice the slower one, the latter lies in $[k_0,2k_0]$, and the slow-channel fraction lies in $[1/4,3/4]$. The fast rate can be arbitrarily large. We maximize the separation of the two four-dimensional model sets under coordinatewise bounded noise. The unique optimal spacing is $-\log(q_*)/k_0\simeq0.7139052152/k_0$, where $q_*$ is the root isolated above. The sharp symmetric error threshold is approximately $0.00097925270$ times the guaranteed total initial decay amplitude. Two opposite rate/fraction corners attain the bound, both with rate ratio two. The certificate verifies sharpness, the continuous minimax inequalities, and the algebraic enclosure. Equal spacing, the stated uncertainty ranges and deterministic absolute error specify this design problem.
