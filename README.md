# 一般低垂的形式化证明

[English](README.en.md) · [物理分区](物理/README.md) · [化学分区](化学/README.md) · [物理中文论文](物理/paper/paper-zh.pdf) · [Physics manuscript](物理/paper/paper-en.pdf)

本次的第 1、2、4 题分别研究树的四色重构、Steiner 三元系的不可排序性和带反转词公式的避免指数。每题的数学结论、Lean 定理及可重跑的计算收录在 [物理](物理/README.md)。

数学物理分区收录多相时钟、周期 Schrödinger 层堆、Ising 挫折和 Werner 支撑四题，以及三项后续研究。每项均可查阅 Lean 证明与独立计算。[七项研究](物理/05-mathematical-physics/README.md) · [首创性核查](物理/05-mathematical-physics/records/priority-zh.md)

化学分区收录三个实验设计问题：四次读数的最优采样间隔、一个波长失真时的浓度估计，以及可能丢样时的淬停排程。每题均可单独复现。[化学论文](化学/paper/paper-zh.pdf) · [逐题复现](化学/REPRODUCE.md) · [Opus 5.5 审阅与验证日志](化学/review/README.md)

## 此前的三个课题

### 图幂最优着色、等和分拆与四生成元数值半群

[English](README.en.md) · [中文论文](paper/paper-zh.pdf) · [English paper](paper/paper-en.pdf) · [复现指南](REPRODUCE.md)

这里收录三个关于无限族的定理。每题都有纸笔证明、Lean 4 证明、独立计算和文献对照。

| 课题 | 结论 | 形式证明 |
| --- | --- | --- |
| 整数距离图 | 对每个 $p\ge4$，图 $D(1,2p)$ 的 $(2p-4)$ 次幂恰需 $W=p(2p-5)+1$ 色。任意最优着色中，两点同色当且仅当它们模 $W$ 同余。 | [色数与全部最优着色](lean/Subcritical.lean) |
| 指定组大小的等和分拆 | 若 $k\ge1000$、$29/10\le(n+1)/k\le3$ 且 $n(n+1)/(2k)$ 为整数，就能显式构造一个通过全部前缀容量条件、却无法实现的组型。区间内每个有理斜率 $a$ 的直线 $n=ak-1$ 上都有无穷多个这样的点。 | [组型与无穷性](lean/Band.lean) |
| 四生成元数值半群 | 对截断矩形上的一族半群，分别确定 Apéry 集公式和伪 Frobenius 集公式成立的充要条件。在后一阈值及以上，固定末行之前的满行数后，末行长度决定半群的型。 | [两条锐阈值](lean/TightThreshold.lean) · [成员判据、边界与型](lean/TruncatedSemigroup.lean) |

### 一、每个最优着色都必须周期化

在整数线上允许走 $\pm1,\pm2p$。给定 $s=2p-4$，凡是能在 $s$ 步内互达的不同整数，都必须异色。证明的关键是三个同色点按升序排列时，首尾至少相距 $2W$。恰好相距 $2W$ 时，中间一点必须在正中间。将含 $2W$ 个顶点的窗口右移一格，就能迫使每个最优着色重复，最小正周期恰好是 $W$。例如 $p=4,5,6$ 时分别需要 **13、26、43 色**。[独立图搜索](scripts/check_graph.py)

仓库还给出另一种着色规则的精确值：一种颜色要求距离大于 1，其余颜色要求距离大于 $s$。对正整数 $p,s$ 且 $s\ge2p-3$，设 $L=2p(s+1-p)+p$，恰需 $1+\lceil (p+1)L/(2p+1)\rceil$ 色。较高参数范围与循环图独立数的已有结果重合。[补充定理](lean/PackingAll.lean) · [文献对照](records/research.md)

### 二、每个前缀都有足够容量，为什么还分不出来？

把 $1,\ldots,n$ 分成 $k$ 组，每组应有相同的和 $S$。按大小升序排列各组，若前 $j$ 组共有 $T$ 个位置，这 $T$ 个最大的标签之和至少应为 $jS$。本构造只用大小 **2、3、6、7**，恰有六个三元组。在 $n=3160,k=1090,S=4582$ 时，四种组数分别为 $867,6,111,106$。所有非空真前缀的最小余量仍有 1737，但二元组和三元组至少需要 1740 个不小于 $S-n$ 的标签，实际只有 1739 个。[逐前缀复算](scripts/check_partitions.py)

### 三、哪一次伸缩开始，两张半群公式才正确？

令 $2\le M<h$、$1\le c\le h$、$A=Mh+c$。取与 $A$ 互素的正整数 $d$，考虑

$$H=\langle A,A+d,A+hd,A+(h+1)d\rangle.$$

把 $0\le r<A$ 写成 $r=ih+j$，其中 $0\le j<h$。每个格点的预期 Apéry 元，即剩余类 $dr\bmod A$ 中的最小半群元，为 $w=\max(i,j)A+dr$。这张表对全部格点成立，当且仅当 $d\ge D_A=\min(h-c,\max(0,h-M-2))$。论文列出的四段边界上，$w-A$ 恰好给出所有伪 Frobenius 数，当且仅当 $d\ge D_P=\min(h-c,h-M-1)$。在此范围，型在 $c<M,c=M,c>M$ 三种情形下分别为 $2M-1,2M,2M+1$。

取 $M=2,h=6,c=1$，则 $A=13,D_A=2,D_P=3$。当 $d=1$ 时，表中预言的空隙 $57=3\cdot19$ 已属于半群。当 $d=2$ 时，Apéry 公式已完全正确，但候选伪 Frobenius 数 $37$ 加生成元 $25$ 得到的 $62$ 仍是空隙。到 $d=3$，两表都成立。[数值计算](scripts/check_semigroups.py) · [满矩形的导子与型](lean/RectangularSemigroup.lean)

### 核验记录

- 本项目用 Lean 4.11.0 从源码构建，每题都可以单独编译。仓库列出主定理的完整类型和传递公理依赖。[Lean 记录](records/lean-audit.txt)
- 三个 Python 程序分别从图的四种步长、实际标签和、半群生成元出发复算。数值记录附有范围与退出状态。[计算记录](records/numerical-check.txt)
- 双语手稿逐题给出证明；文献记录注明已知子族、已有方法和本项目确定的参数范围。手稿由 AI 辅助撰写，尚未经期刊同行评审，优先权仍待确认。[文献核对](records/research.md) · [论文源文件](paper)
