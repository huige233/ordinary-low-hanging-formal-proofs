# 数学

[English](README.en.md) · [仓库首页](../README.md)

## 未知基点标量乘法的并行加减链

固定任意正整数 $d$，对 $2^k-d$ 的最小深度标量乘法，纯加、加减的最优工作量最终逐轮恰增两门。若 $d$ 有 $L$ 个二进制位，$k\ge5L+1$ 即可。在每个合法深度，$\lceil10L/3\rceil$ 个通道足以达到无限宽最优值。专题还给出 $1\le d\le33$ 从七轮起的精确工作量和最少通道数，并分类加减工作量最高的三层。[Lean 证明、坐标引理与复现](parallel-scalar-chains/README.md) · [中文论文](parallel-scalar-chains/paper/paper-zh.pdf) · [English paper](parallel-scalar-chains/paper/paper-en.pdf) · [首创性核查](parallel-scalar-chains/records/priority-zh.md)

后续手稿给出三个无穷族。在最少轮数下，第三个点寄存器对 $37\cdot2^t+3$（$t\ge4$）恰省一道门，并达到无限存储、无限通道的最优值。容许 $f$ 个新输出丢失时，对每个固定 $d>0,f\ge0$，$2^k-d$ 的最坏最优门数最终每轮恰增 $2(f+1)$。取 $k=2^s$，计算 $2^k-1$ 的门数最少纯加链，其最小深度超出 $k$ 的部分为 $\Theta(\log_2 k)$。[中文论文与验证范围](parallel-scalar-chains/paper/resources-zh.pdf) · [English paper](parallel-scalar-chains/paper/resources-en.pdf)

## 毛虫树、Steiner 三元系与带反转的词（第 1、2、4 题）

第一题研究如何从四色着色多项式重构四脊点毛虫树。第二题构造一个不可排序的 27 阶 Steiner 三元系。第四题确定带反转公式 $\psi_4$ 的避免指数为 5，并给出四字母词的临界长度 30。[题目、结论与证明](trees-designs-words/README.md) · [中文论文](trees-designs-words/paper/paper-zh.pdf) · [English paper](trees-designs-words/paper/paper-en.pdf) · [逐题复现](trees-designs-words/REPRODUCE.md)

## 图幂最优着色、等和分拆与四生成元数值半群

这组三题分别刻画一族整数距离图幂的全部最优着色，构造满足前缀容量条件却无法实现的等和分拆组型，并确定一族数值半群的 Apéry 集和伪 Frobenius 集公式各自成立的阈值。[题目、结论与证明](graphs-partitions-semigroups/README.md) · [中文论文](graphs-partitions-semigroups/paper/paper-zh.pdf) · [English paper](graphs-partitions-semigroups/paper/paper-en.pdf) · [逐题复现](graphs-partitions-semigroups/REPRODUCE.md)
