# 并行加减链的首创性核查

首轮核查于 2026 年 11 月 29 日完成，11 月 30 日补查第三层、$2^k-17$、$2^k-33$ 及固定亏损的稳定律。论文中的工作量是精确整数系数的二元运算数。初始仅有 1，倍增计一次，差取正值，中间结果可共享，下界允许任意宽度。标量位于 $2^{k-1}<n\le 2^k$，轮数固定为最小值 $k$。计时、无深度约束的最短链、模群阶指数、固定基点预计算都可能给出不同的最优值。[中文论文](../paper/paper-zh.pdf) · [English paper](../paper/paper-en.pdf) · [Lean 定理](../lean/Chains.lean)

## 逐项判断

| 要核查的命题 | 已查到的重合 | 对首创性表述的影响 |
| --- | --- | --- |
| $k\ge4$ 时，$W_\pm(k,n)=2k-3$ 当且仅当 $2^k-n\in\{2,3,5\}$ | 已有二进制上界、纯加最高项的完整梯子、$n=27$ 的五轮七门实例；$k=4$ 的三个正例也能从已知顺序下界和二进制上界合得。 | 未在核查的原文中找到有符号、任意宽度、对整个区间成立的次高值分类。候选贡献是三族下界加上对其余标量的排除。 |
| $k\ge5$ 时，$W_+(k,2^k-9)=2k-3$ 且 $W_\pm(k,2^k-9)=2k-4$ | 两侧构造可从已有方法给出。$23,55$ 的顺序最短加减链长已有记录。同一家族在大参数时的**顺序**分离也能由经典下界推出。 | 未在核查的原文中找到固定最小深度后、对所有 $k\ge5$ 同时给出两个精确最优值的定理。候选贡献是两个宽度无关的匹配下界，以及对每个参数恰省一次。 |
| $k\ge6$ 时第三层 $W_\pm=2k-4$ 的九个亏损量 | 在首个区间，九个正例中有四个可用已知顺序下界八门配合双通道上界。本专题原有的父节点引理已经覆盖 $4,6,7,9$ 四个亏损量。 | 这次证明补入 $10,11,13,19,21$ 五族，并排除整个区间的其余标量。已查来源中未定位到一般的九族充要条件。 |
| $2^k-17$ 在 $k\ge7$ 时恰省两门，$k=6$ 时恰省一门 | $47$ 的顺序最优值 $(8,7)$ 已有记录。双通道二进制与有符号构造给出一般上界。 | 已查来源中未定位到在最少轮数下，对任意宽度给出一般精确二门差的结果。 |
| 两种模型在 $1\le d\le33$、$k\ge7$ 的逐轮增量均恰为二 | 纯加二进制上界在前 32 项达到所给值。Altman 已证明固定整数反复倍增后顺序链长的稳定性。 | 本文固定 $2^k-d$ 的亏损及最小深度。未在所查来源中定位到这 33 项的统一阈值、精确最优值及任意宽度下界。 |
| $2^k-33$ 在 $k\ge7$ 时恰省两门 | $95,223$ 的顺序纯加长度为 $9,11$，顺序加减长度为 $8,10$。两例的加减下界由已知数据给出。 | 对应的最小深度纯加值为 $10,12$。已查来源中未定位到这两个模型对整个参数族的精确二门差。 |
| 对每个固定正整数 $d$，两类链在最小深度的最优工作量最终逐轮恰增二，充分阈值为 $5(\lfloor\log_2 d\rfloor+1)+1$ | 双通道最小深度、纯加的二进制工作量上界、顺序链对反复倍增的稳定律均有先例。 | 已查来源中未定位到对任意 $d>0$ 和任意固定宽度上限 $w\ge2$ 或无限宽成立的增量二定理。阈值是一个已证上界，最早稳定深度随亏损和资源限制而定。 |

## 次高工作量分类

1. **纯加最高项已有明确先例。** Gashkov 与 Sergeev（2006）第 3 节末给出并行二进制构造，深度为 $\lceil\log_2 n\rceil$，工作量为 $\lfloor\log_2 n\rfloor+h(n)-1$，其中 $h$ 是二进制位重。英文版第 9 节末（第 617 页）明确写出 $2^k-1$ 的唯一最小深度梯子及长度 $2k-2$。本文把必要父节点对的论证延伸到加减模型，并形式化了等号时的系数集合。第 9 节定理 4 的一般构造容许深度 $\lfloor\log_2 n\rfloor+2$，对非二次幂比这里多一轮。[期刊和俄文原版](https://www.mathnet.ru/eng/dm80) · [作者上传的英文全文](https://www.researchgate.net/publication/250969471_An_application_of_the_method_of_additive_chains_to_inversion_in_finite_fields)
2. **次高族有一个可逐门比对的实例。** 同文英文版第 608 页对照 $n=27$ 的两条链。其中一条可分为 $2\mid 3,4\mid 8\mid 11,16\mid 27$，深度五、工作量七，即 $k=5,d=5$ 的上界。另一条链长六，按其给定依赖需要六轮。前者也能作为有符号模型的上界。要证明五轮内任一加减调度都不能只用六门，仍需要下界。[原文中讨论 27 的段落](https://www.researchgate.net/publication/250969471_An_application_of_the_method_of_additive_chains_to_inversion_in_finite_fields)
3. **首个区间的三条下界也能从旧定理推出。** $11,13,14$ 都是三位重数，最高位号为 3。Moody 与 Tall（2019）在定理 1.1 后结合 Volger 的结果指出，这类数的最短顺序加减链长为最高位号加二。任何并行调度都可按轮顺序展开，故至少付五次；已有的二进制构造又能在四轮内做到五次。这一推论只涉及 $k=4$ 的正例。对一般 $k$，用 $2(2^{k-1}-1)$ 构造 $2^k-2$ 也只给出上界，因为末轮还可能采用亏损量为 $(0,2)$ 的拆分。[Moody 与 Tall，第 158 页](https://nntdm.net/papers/nntdm-25/NNTDM-25-2-155-168.pdf) · [Volger 的论文](https://doi.org/10.1016/0020-0190(85)90085-7)
4. **全区间的上界可以在旧构造中解释。** 至少缺两位的整数可直接代入已知二进制界。只缺第 $j\ge3$ 位的整数可写成 $-1+2^j+\sum_{i=j+1}^{k-1}2^i$，用低位到高位的双通道有符号累加计得 $2k-1-j$ 门。Phalakarn 等人（2018）第 2.3 节定理 1 记载双处理器能达最小轮数，第 3 节优化该架构上给定倍点、点加耗时的表示。Huang 等人（2025）引理 4 列出了纯加双行构造及运算数。这些上界解释了为何只剩三个候选亏损量；确证三者达到次高仍需对所有调度作下界论证。[2018 年期刊全文](https://www.jstage.jst.go.jp/article/ijnc/8/2/8_166/_article/-char/en) · [2025 年论文](https://eprint.iacr.org/2025/212)

## $2^k-9$ 的两种分离

**固定最小深度。** $2^k-9$ 恰好缺第 3 位，因此纯加二进制法给 $2k-3$ 门，上一段的有符号展开给 $2k-4$ 门，两者都在 $k$ 轮内完成。要从两个上界得到分离，需要分别排除少一门的所有纯加调度和所有加减调度。手稿第 3 节从末轮往前追两个输入。深度四时，持有和为 23 的一对输入最少需纯加六门或加减五门；亏损量的归纳把这个差别保留到每个 $k$。[父节点下界](../lean/Chains/Deficit.lean) · [有限起点](../lean/Chains/Small.lean)

**顺序情形已有可推导的同族分离。** 记 $\ell_+,\ell_\pm$ 为不固定深度时的最优长度。连续倍增 $k$ 次再减 $8$ 和 $1$，给出 $\ell_\pm(2^k-9)\le k+2$。Schönhage（1975）的下界给出 $\ell_+(n)\ge\log_2 n+\log_2 h(n)-2.13$。这里 $h(2^k-9)=k-1$，当 $k\ge19$ 时，$(1-9/2^k)(k-1)>2^{4.13}$（左端递增，在 $k=19$ 已满足）。故 $\ell_+(2^k-9)>k+2$。这是将本文参数代入已有定理所得的推论；差距甚至随 $k$ 无界。本文的“恰差一次”只在深度固定为 $k$ 时成立。[Schönhage 原文摘要及公式](https://www.sciencedirect.com/science/article/pii/0304397575900080)

**两个小参数的直接对照。** Moody 与 Tall 的命题 2.1.6 在 $a=4,d=0$ 时给 $23=2^4+7$ 的 Lucas 加减链长六；定理 1.1(6) 同时给普通加减下界六，因为 23 的最小有符号位重为三。OEIS 的作者数据也记录了顺序最短长度 $\ell_\pm(23)=6,\ell_\pm(55)=8$。因此把既有顺序下界与五轮、六轮的有符号构造合并，这两个参数的有符号等号都已可得。Tall 与 Sanghare（2013）例 2.4 还给过 $55$ 的八门链，所列依赖本身深度八；本文六轮调度可写作 $2\mid4\mid8\mid7,16\mid23,32\mid55$。对 $k\ge7$，上述顺序上界 $k+2$ 已严格小于深度 $k$ 的有符号下界 $2k-4$。[Moody 与 Tall 原文](https://nntdm.net/papers/nntdm-25/NNTDM-25-2-155-168.pdf) · [OEIS A128998 原始数据，偏移量 1](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A128/A128998.seq) · [Tall 与 Sanghare 的例 2.4](https://eprint.iacr.org/2013/466.pdf)

## 第三层与 $2^k-17$ 的补查

第三层亏损集合为 $T=\{4,6,7,9,10,11,13,19,21\}$。在 $k=6$ 的首个区间，把九个标量按递增顺序列出，可直接看出哪些下界已由顺序数据给出。

| $n$ | 43 | 45 | 51 | 53 | 54 | 55 | 57 | 58 | 60 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 已收录的顺序最短加减链长 | 7 | 7 | 7 | 8 | 7 | 8 | 8 | 8 | 7 |
| 本文六轮的最少加减门数 | 8 | 8 | 8 | 8 | 8 | 8 | 8 | 8 | 8 |

其中 $53,55,57,58$ 已可从顺序数据得到八门下界。$53,57,58$ 的二进制上界为八门，$55$ 的八门上界由有符号双通道累加达到。其余五个目标的顺序值为七，需要再用轮数约束排除七门。在 $47$ 处，OEIS A003313 与 A128998 从索引 $n=1$ 起的两列分别给出八和七。论文第 5 节的两条六轮调度恰好同时达到这些顺序下界。将该特例或第三层的四个已知下界单列为首创都缺乏依据。[纯加表原始条目](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A003/A003313.seq) · [加减表原始条目](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A128/A128998.seq)

Nöcker（ISSAC 2000）第 3.4.1 节的算法 2 已明确使用两个处理器逐轮算二次幂及累加。代入缺第 4 位的整数就给出纯加上界 $2k-3$。在 Phalakarn 等人的右向左架构中用 $16-1$ 作起始部分和，也能导出 $2k-5$ 的有符号上界。本文的新下界用到同一轮必须保留哪些不同的系数，允许在任意宽度下共享中间结果。若解除深度约束，只需连续倍增 $k$ 次再减去 $16$ 和 $1$，至多 $k+2$ 门；从 $k=8$ 起，这已小于 $2k-5$。位重仍为 $k-1$，与上一节同理，Schönhage 的已发表下界在 $k\ge19$ 时也能推出该族的顺序分离。[Nöcker 原文](https://doi.org/10.1145/345542.345645) · [有符号表示与调度](https://www.jstage.jst.go.jp/article/ijnc/8/2/8_166/_article/-char/en) · [Schönhage 下界](https://www.sciencedirect.com/science/article/pii/0304397575900080)

补查覆盖三条线索。第一条使用 *minimum-depth parallel addition/subtraction chains*、*powers of two minus 17 / single missing binary digit* 和 $47,111,239,495$ 定位参数族。第二条按 *third largest minimum size*, *near powers of two*, *exact depth-size synthesis* 找分层分类和逐实例求解器。第三条用俄文 *параллельные аддитивные цепочки минимальной глубины* 追到 Gashkov–Sergeev 的纯加结果及 Sergeev 关于二次幂基底的工作；后者将二次幂作为基底，这里则须逐轮付费生成。复查到的整数规划和 MaxSAT 工作支持固定目标的计算，没有在这些来源中定位到上述两个全参数同题定理。[俄文原文](https://doi.org/10.4213/dm80) · [Sergeev 的模型](https://doi.org/10.4213/mzm13984) · [整数规划](https://arxiv.org/html/2306.15002) · [MaxSAT](https://www.usenix.org/system/files/usenixsecurity25-vos.pdf)

## 固定亏损的稳定律与 $2^k-33$

Altman 的定理 1.5 给出经典的顺序纯加稳定性。固定 $m$ 后，存在阈值 $t_0$，使 $\ell(2^t m)=\ell(2^{t_0}m)+(t-t_0)$。该文的 *defect* 是 $\ell(n)-\log_2 n$。本文所说的亏损为整数 $2^k-n$。从 $n_k=2^k-d$ 到下一目标时有 $n_{k+1}=2n_k+d$，可用轮数也由 $k$ 增至 $k+1$。两者的参数和所优化的函数均有差别。[Altman 论文及定理 1.5](https://arxiv.org/abs/1409.1627)

对 $1\le d\le32$，$2^k-d$ 的 $k$ 位二进制展开是 $d-1$ 的逐位补，位重为 $k-h(d-1)$。代入 Gashkov–Sergeev 的二进制构造已给出 $2k-2-h(d-1)$ 门的纯加上界。对 $d=33$，同一构造给 $2k-3$ 门，而论文第 6 节的纯加构造利用 $A+3(A-11)$ 达到 $2k-4$ 门。取 $j=5$ 的右向左有符号累加给 $2k-6$ 门。候选贡献在于对任意宽度证明匹配下界，并同时确定整段中哪些亏损允许减法省门。[最小深度二进制构造](https://www.mathnet.ru/eng/dm80) · [右向左双处理器算法](https://doi.org/10.1145/345542.345645) · [有符号表示](https://www.jstage.jst.go.jp/article/ijnc/8/2/8_166/_article/-char/en)

| 目标 | 已记录的顺序纯加、加减 | 最小深度 | 本文纯加、加减 |
| --- | --- | --- | --- |
| $95=2^7-33$ | $(9,8)$ | 7 | $(10,8)$ |
| $223=2^8-33$ | $(11,10)$ | 8 | $(12,10)$ |

纯加值取自 OEIS A003313 的索引 95、223。Mihm 的 2025 年荣誉学位论文附录 A 第 26 页给出顺序加减长度。结合有符号上界，这两例在最小深度的加减等号已可推出。深度约束在纯加一侧各增加一门。[OEIS 两列原始数据](https://oeis.org/A003313/b003313.txt) · [Mihm 附录 A](https://www-users.cse.umn.edu/~reiner/HonorsTheses/Mihm_thesis.pdf#page=26)

本轮检索组合了 *minimum-depth parallel addition and addition-subtraction chains*、*fixed deficit / near powers of two*、*stable addition chain length*、*2^k−33* 及 $95,223$。核对了并行构造、顺序稳定性、顺序链长表和已有的逐实例深度求解模型。在这些来源中未定位到两种运算模型对 $1\le d\le33$ 的同一最小深度稳定律，或 $d=33$ 的全参数二门差。[逐实例深度约束求解](https://www.usenix.org/system/files/usenixsecurity25-vos.pdf) · [本专题的数学陈述](../lean/Chains.lean)

## 任意固定正亏损的最终稳定律

2026 年 11 月 30 日进一步按 *minimum depth, parallel exponentiation, powers of two minus a fixed integer, exact work, eventual stability* 及俄文 *аддитивные цепочки минимальной глубины, длина, нижняя оценка* 检索。Nöcker 的双处理器构造给出最小轮数，Gashkov–Sergeev 第 3 节可得纯加最小深度的二进制上界。后者第 9 节给出的渐近最优长度构造允许 $\lfloor\log_2 n\rfloor+2$ 轮，对充分大的 $n=2^k-d$ 即 $k+1$ 轮。一个额外轮次本身足以改变主项，例如 $d=1$ 时有符号模型在 $k+1$ 轮内只用 $k+1$ 门。[Nöcker 原文](https://doi.org/10.1145/345542.345645) · [Gashkov–Sergeev 原文](https://www.mathnet.ru/eng/dm80) · [Sergeev 的成果说明](https://igorssergeev.github.io/)

另一类相近文献研究流水线加移位电路，在最小加法深度下减少运算数。其硬件模型允许把乘以二次幂实现为免费连线。2017 年的研究在图 2、图 3 用 $47X$ 给出三层四次加法和两层两次减法的实现，式 (3) 明确允许输入、输出移位。本文的倍增每次占一门、一轮。Altman 对顺序链的稳定结果则固定被反复倍增的整数，其独立变量、单位增量和深度条件见上一节。[加移位论文的定义及 47 的例子](https://doi.org/10.1186/s13634-017-0466-z) · [Altman 定理 1.5](https://arxiv.org/abs/1409.1627)

本次候选贡献是对每个 $d>0$ 找到可增删的双门轮次，推出两种模型的最优工作量在显式对数阈值后逐轮恰增二。对给定模型和宽度，最早稳定深度可由一个有限区间的精确计算确定。$d=34,35$ 的数值由随稿 Python 复算。一般性的结论及阈值已由 Lean 对所有参数验证。以上来源中尚未定位到同题定理。[一般定理](../lean/Chains/Eventual.lean) · [增删一轮的引理](../lean/Chains/DepthShift.lean) · [最早阈值复算](../scripts/stability_onset.py)

## 达到无限宽最优值的通道数

2026 年 11 月 30 日，按 *minimum-depth parallel addition chains, optimal work, two processors* 以及 *minimum processors, critical path, binary precedence graph* 分别核查标量链和调度文献。Nöcker 的算法 2 已用双处理器达到最小深度。Gashkov–Sergeev 给出最小深度的二进制工作量上界。这里要求同一调度同时达到无限宽下的最少门数。给定依赖图时，Coffman–Graham 的算法已能求双处理器最短调度，Fernandez–Bussell 还专门研究了在关键路径长度内完成给定图所需的处理器数。处理器最小化本身已有长期研究。[Nöcker 算法 2](https://doi.org/10.1145/345542.345645) · [Gashkov–Sergeev](https://www.mathnet.ru/eng/dm80) · [Coffman–Graham](https://doi.org/10.1007/BF00288685) · [Fernandez–Bussell 的摘要](https://dlnext.acm.org/doi/10.1109/TC.1973.5009153)

Brent 的引理 2 给出 $w$ 个处理器的用时上界 $k+(C-k)/w$。轮数取整后，在 $C-k<w$ 时即可推出仍为 $k$ 轮。本文利用后一轮每个门最多读取两个输入，把充分范围扩大到 $2(C-k+1)\le3w$，包括 $w=2,C=k+2$ 的边界。再结合固定亏损的稳定律，得到与 $k$ 无关的 $\lceil10L/3\rceil$ 通道上界。所查论文中尚未定位到这个固定亏损的上界。这个核查并未确定二元依赖图重排不等式在一般调度文献中的最早出处。[Brent 原文引理 2](https://maths-people.anu.edu.au/brent/pd/rpb022.pdf) · [本专题形式化](../lean/Chains/Width.lean)

单通道部分还与经典纯加链的一个小步分类重合。单通道若在某轮不提高最大值，随后即使一直倍增也达不到 $2^{k-1}<n$，故最小深度的每个单通道门都是提高最大值的加法。二进制位重为一或二的目标恰可在 $k$ 门达到，这已解释有限区间中的 55 个单通道目标。本次 Python 对其余 968 个目标另外排查了无限宽调度能否优于双通道，结果仅覆盖 $2\le n\le1024$。[Thurber 对既有小步下界的回顾](https://msp.org/pjm/1973/49-1/pjm-v49-n1-p25-p.pdf) · [Clift 对零、一个小步的说明](https://additionchains.com/crouton.pdf) · [可复算的宽度比较](../scripts/width_frontier.py)

## 逐实例求解与模型边界

- Abbas 与 Gustafsson 的整数规划可加入深度约束（第 III-C 节）。第 IV 节含 23 的计算要求同时产生 $\{23,41,67\}$，多个目标可以共享运算。Vos、Conti 与 Erkin 的 MaxSAT 模型更为接近（第 5.1 至 5.3 节，特别是式 (7)）。令平方与普通乘法同价，取精确整数指数且只给初始一次幂，就可以对固定 $n$ 求本文的纯加最优值。其表 1 报告求解时间。逐个可求解的事实已有明确先例。[Abbas 与 Gustafsson 原文](https://arxiv.org/html/2306.15002) · [Vos 等人原文](https://www.usenix.org/system/files/usenixsecurity25-vos.pdf)
- Phalakarn 等人（2016）的定义 12、14 和定理 22 处理 $q$ 进制、多操作数加减链；一次链步骤可以含多个操作数，必须另给二元运算的拆分才能换算这里的深度及工作量。扩展 twisted Edwards 坐标则直接采用 Hisil 等人的公式。仓库贡献是交换环恒等式和乘积分层的 Lean 核查。[2016 年论文](https://eprint.iacr.org/2016/899) · [Hisil 等人原文](https://eprint.iacr.org/2008/522) · [EFD 中的具体公式](https://www.hyperelliptic.org/EFD/g1p/auto-twisted-extended-1.html#addition-add-2008-hwcd-3)

## 三个资源问题

2026 年 12 月 2 日补查。对寄存器题使用 *addition chains with a bounded number of registers*、*restricted memory*、*minimum depth* 及 $299,595,1187$。Sauerbrey–Dietel 已比较运算数和寄存器开销，Parker–Plater 的论文直接研究有限寄存器加法链。本文同时规定只读输入、两个并行门及最少轮数。所查来源中未定位到 $t\ge4$ 的该族下界或恰好三个寄存器即可达到不限存储与通道的最优值。单寄存器的奇数界则是末门的直接推论。[Sauerbrey–Dietel](https://doi.org/10.1007/3-540-47555-9_15) · [Parker–Plater](https://doi.org/10.1016/j.ipl.2004.02.015)

对结果丢失检查了 *omission faults, replicated task graphs, fail-silent processors, fault-tolerant scalar multiplication* 及 *adaptive schedules, adversarial gate-output erasures, minimum depth*。Girault 等人 2001 年研究有静默、遗漏故障的实时任务图，以及运算和通信的复制。Zhou 等人研究 Montgomery 梯子硬件的并发检错。复制是已知方法。本文在轮末得知擦除位置，允许修改后续门的父对，在最少轮数内保证交付精确整数系数。所查来源中未定位到任意 $k\ge2,f\ge0$ 的 Mersenne 匹配下界、$2^k-2$ 在一次丢失下的精确式，或对每一固定 $d>0,f\ge0$ 的最终增量 $2(f+1)$。[Girault 等人的模型与摘要](https://lacl.u-pec.fr/dima/work/euromicro01.html) · [Zhou 等人](https://doi.org/10.1587/elex.18.20210160)

对 Mersenne 题检查了 *minimal depth of shortest addition chains*、*Mersenne numbers, one extra round, circuit size*、俄文并行加法链，以及 $255,65535$。Gashkov–Sergeev 第 9 节给多一轮的渐近工作量界及最小深度的纯加梯子；经典 Brauer 构造已给 $k=2^s$ 的顺序上界 $k+s-1$。Vos 等优化给定实例的深度与门数。本文需要的是固定深度 $k+1$ 超过该顺序上界的证明。在所查原文中未定位到这个无穷族下界。十七轮的 $65535$ 精确值可能已在未索引的求解器输出中出现，不单独主张其发表优先权。[Gashkov–Sergeev](https://www.mathnet.ru/eng/dm80) · [深度与门数前沿](https://www.usenix.org/system/files/usenixsecurity25-vos.pdf) · [双语手稿中的证明与核验范围](../paper/resources-zh.pdf)

Gashkov 与 Sergeev 也明确讨论过「最短链的深度」和小整数实例，故同时关注这两种最优性已有先例。补检 *depth of a shortest addition chain, excess depth, binary weight, doubling paths* 还查到 Masierak 的预印本。它以倍增段、路径和进位控制顺序最短链 $\ell(2^t n)$ 的稳定起点，和本文的计数方法有相近之处。本次手稿的目标是门数全局最少时，沿 $k=2^s$ 的 Mersenne 标量 $2^k-1$ 必须付出的额外并行轮数。已查来源中未定位到其 $\Theta(\log_2 k)$ 下界和上界配对；顺序上界及倍增路径计数手法各自已有先例。[Gashkov–Sergeev 的讨论](https://doi.org/10.1007/s10958-013-1350-5) · [Masierak 预印本](https://arxiv.org/abs/2611.37265)

## 检索线索与局限

使用开放网络和 Exa 检索，并回到 Math-Net、期刊原文、IACR ePrint、USENIX 和 arXiv 核对定义及定理。关键词覆盖 *parallel addition chain*、*addition-subtraction chain*、*minimum depth / minimal depth / bounded depth*、*minimum size / length / work*、*right-to-left parallel scalar multiplication*，以及俄文“аддитивные цепочки / глубина”、中文“并行加减链 / 最小深度”等变体。按标量检索了 $2^k-9$、$2^k-2^3-1$ 及 $23,55,119,247$；按结构检索了近二次幂、Mersenne 梯子与缺一位的指数。顺序最短链数据另与深度受限的结论逐项比对。

数学公式的上标和减号在索引中经常丢失，已算过的有限实例也可能只存在于程序输出、学位论文或未索引的表格中。各项的优先权判断均限于所列来源和检索日期。Lean 核查数学结论，发表优先权仍需独立的文献证据。
