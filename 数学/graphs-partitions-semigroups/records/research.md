# 三个定理的文献核对

以下编号按所链接版本。每项对应手稿同号章节和一份可单独运行的 Lean 证明。核对日期为 2026 年 11 月 28 日。

## 1. 整数距离图的幂

El Kouabli 与 Faouzi 的引理 2.1（第 232 页）给出 $D(1,t)$ 的距离公式。定理 4.1（第 236 页）在 $d\ge\lceil t/2\rceil$ 时给出 $d$-distance 色数下界 $t(d+1-\lceil t/2\rceil)+\lceil t/2\rceil$。令 $t=2p,d=2p-4,p\ge4$，它等于 $p(2p-5)=W-1$。推论 4.2（第 237 页）给出等式的范围要求 $d\ge\max(\lceil t/2\rceil,t-2)$。本文用三个同色点的最小跨度将该层的下界提高一个颜色，并证明全部最优着色由模 $W$ 的余类确定。[出版社全文](https://doi.org/10.61091/jcmcc127-17) · [主证明](../lean/Subcritical.lean)

Benmedjdoub、Sopena 与 Bouchemakh 在 §3 研究同一类距离图的二次幂。本文的幂随 $p$ 变化，最小为 4。另一项常见参数是给一种颜色较短的分离距离，对此仓库提供伴随定理。Laouar、Bouchemakh 与 Sopena 的命题 13 用到了相关长短块，其定理 24 给出一部分高参数范围所需的循环图独立数。两个着色定理在 Lean 中使用不同的合法着色谓词。[二次幂论文](https://arxiv.org/abs/1602.09111) · [循环图论文](https://doi.org/10.1142/S1793830923500532) · [伴随定理](../lean/PackingAll.lean)

## 2. 指定组大小的等和分拆

Ebrahem、Hoory 与 Kotlar 的定理 4.2 给出按大标签数目排除等和分拆的方法，引理 6.4 给出在常组大小段检查端点的原则。定理 6.1 处理端点 $n=3k-1$，§7 还列出了截距 $-1$ 的斜率 $5/2,8/3$。问题 7.1 询问哪些斜率、截距支持无穷多个通过全部前缀条件的反例。[原文 §4、§6–7](https://arxiv.org/pdf/2401.00807v2) · [期刊版](https://doi.org/10.1080/10586458.2024.2428936)

Hoory 与 Kotlar 的定理 1.10 对固定比值 $n/k\in(2,24/7)$ 给出无穷族。§2.3 的严格渐近余量也容许固定的平移和取整，仍需处理整除条件。这里给出了统一有限门槛 $k\ge1000$，对 $29/10\le(n+1)/k\le3$ 的每个整除可行点都写出组型。用到的四种组大小固定，三元组数恒为六。还在 Lean 中证明每个约分斜率在截距 $-1$ 的直线上有任意大的可行点。门槛 1000 是充分上界，最小门槛有待确定。[后续预印本定理 1.10、§2.3](https://arxiv.org/html/2605.06071v2) · [主证明](../lean/Band.lean)

## 3. 截断与伸缩的四生成元数值半群

取 $A=Mh+c$ 与正整数 $d$ 互素，生成元取 $A,A+d,A+hd,A+(h+1)d$。在 $d=1$、$A=mh$、$h=m+1$ 的交集上，它们就是 Arslan 半群。Nguyen Thi Dung 的例 3.13 已给出这族伪 Frobenius 单项式与型 $2m-1$。Saha、Sengupta 与 Srivastava 在引理 3.3、3.4 和注 3.6 给出同一族的 Apéry 集、伪 Frobenius 集及型。仓库中完整矩形的导子 $(h-1)mh$ 和型 $2m-1$ 还分别对所有 $2\le m\le h$ 作了形式化。[Dung 的例 3.13](https://doi.org/10.3906/mat-1708-16) · [Arslan 族的两张表](https://arxiv.org/abs/2212.12107) · [矩形证明](../lean/RectangularSemigroup.lean)

Mehta、Saha 与 Sengupta 研究了由等差数列拼接得到的半群。取其 $e=4$ 时，$q=1$ 与本项目的部分正方形矩形重合。另一篇论文定理 3.2–3.3 计算 $q=0$ 子族的两张表；在本记法下 $A=h^2-1,d=1$，亦即 $M=h-1,c=h-1$，满足本文两条锐阈值。Stamate 的综述还给出 Backelin 的无界型例以及另一侧 Cavaliere–Niesi 矩形。四生成元的型可无界已有这些先例。[拼接框架](https://arxiv.org/abs/1802.02564) · [定理 3.2–3.3](https://arxiv.org/abs/2202.12909) · [Stamate，例 3.3–3.4](https://arxiv.org/abs/1801.00153)

O’Neill 与 Pelayo 的定理 3.3 用最短分解长度计算移位半群的 Apéry 集，注 3.5 给出计算方法。将移位取作 $A$，偏移取 $d,hd,(h+1)d$，候选式亦为 $\max(i,j)A+d(ih+j)$，但定理的充分条件是 $A>((h+1)d)^2$，而这里恒有 $A\le h^2$。该文定理 4.8 还在大移位范围给出伪 Frobenius 数双射。Kerstetter 与 O’Neill 的定理 6.5 给出加权推广，各权重取一仍有同一限制。直接把 $d$ 当移位将给常数生成元 $A$ 零权重，超出其正权假设。[O’Neill–Pelayo，定理 3.3、4.8](https://arxiv.org/pdf/1708.09527v2) · [Kerstetter–O’Neill，定理 6.5](https://arxiv.org/pdf/1909.04281v3)

本文在固定 $M,h,c$ 后允许所有正的互素伸缩 $d$。判定全部格点的 Apéry 公式与判定四段边界的伪 Frobenius 公式分别有充要条件。必要性分别来自首行角点的一次卷回表示，以及两个预言的伪 Frobenius 数彼此矛盾；因而第二项判定可以独立于第一张表提出。两阈值不同的参数确实存在。满足第二条阈值时，四段边界给出从一个有限整数区间到所有伪 Frobenius 数的双射。[精确阈值](../lean/TightThreshold.lean) · [成员、边界及枚举](../lean/TruncatedSemigroup.lean)

此次核对限定于列明论文、版本和参数交集。是否还有等价表述，及三项结果各自的发表优先权，尚待领域研究者和同行评审确认。
