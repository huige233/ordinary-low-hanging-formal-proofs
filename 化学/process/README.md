# 有限样品与计时误差下的最优淬停 / Minimax quench scheduling

一批中间体要在尚未耗尽时留样。把有限等份样品分配到哪些淬停时刻，才能在反应速率未知、计时有误差且允许丢样时，保证留下一份含量尽可能高的样品？本节给出最优的非自适应时间表，也给出任何交错排程都必须遵守的样品数下界。

## 模型与猜想

封闭、恒容、均匀的连续一级反应为 $A\xrightarrow{\lambda}B\xrightarrow{r\lambda}C$，初始摩尔分数 $(1,0,0)$，其中 $0<L\le\lambda\le U$，$0<r\le2$，并允许 $r=2$。各等份样品来自同一批次，速率相同。为每份样品预先选定正时刻 $t_i$，实际停止时刻是 $q_i t_i$；$q_i$ 可分别取 $[q_-,q_+]$ 中任何数，$0<q_-\le q_+$。至多 $f$ 份样品可被任意丢弃，$0\le f<N$。目标是**未丢失样品中的最高中间体分数**，所有不确定量和丢样均按最坏情形计算。

设 $m=f+1,\ k=\lfloor N/m\rfloor,\ R=U/L,\ D=R^{1/k},\ J=q_+/q_-,\ S=JD$。猜想是把每个时刻各安排 $m$ 份样品并按几何级数选时，能够达到所有 $N$ 时刻排程中的最优值。特别地，剩余 $N\bmod m$ 份可以自由排程，却不能提高最坏情形的保证。

## 结论与时间表

令 $z$ 是 $z+z^S=1$ 在 $[1/2,1)$ 上的唯一解，$a=-\log z$。最佳保证为

$$V=z(1-z).$$

把 $m$ 份样品安排在各个时刻 $t_i=a/(q_-LD^i)$，$0\le i<k$。额外的样品可放在任一时刻。在 $S=1$ 的边界，$z=1/2$，$V=1/4$。一维单调求根即给出任意参数的可执行时间表。

### 证明

1. 令 $x=\lambda t$。中间体分数为 $B_r(x)=\int_0^x e^{-u}e^{-r(x-u)}\,du$，可由积分因子直接解质量作用方程得到。每个 $x>0$ 上它随 $r$ 下降，故只需设计 $r=2$ 的情形，对手也可选 $r=2$。这时 $P(x)=e^{-x}(1-e^{-x})$。对于任一目标 $v\in(0,1/4]$，令 $z_v=(1+\sqrt{1-4v})/2$、$a_v=-\log z_v$、$b_v=-\log(1-z_v)$。二次式分解表明 $P(x)\ge v$ 当且仅当 $a_v\le x\le b_v$。
2. 一份安排在 $t$ 的样品要对全部允许的计时误差保证 $v$，等价于 $\lambda\in[a_v/(q_-t), b_v/(q_+t)]$。若左端大于右端，该样品无法保障任何速率。给定 $\lambda$，至少要有 $m$ 份这样的样品。充分性来自最多丢 $m-1$ 份；必要性来自把所有受保障样品丢弃，同时对其余每一份分别选择一个使其低于目标的计时误差。这里用到了允许各样品独立取误差值。
3. 对所给 $z$，$1-z=z^S$，所以 $b_V=Sa_V$。第 $i$ 组样品受保障的速率范围恰是 $[LD^i,LD^{i+1}]$。这些闭区间覆盖 $[L,U]$，每个速率至少有 $m$ 份保障。
4. 任何 $V<v\le1/4$ 都使 $a_v$ 严格增大、$b_v$ 严格减小，所以一份样品能覆盖的速率倍率 $C_v=b_v/(Ja_v)$ 严格小于 $D$。若 $U>L$，取 $k+1$ 个见证速率 $L,LD,\ldots,LD^k$。相邻见证倍率为 $D$，任一时刻至多保障一个见证。全部见证各需 $m$ 份，合计至少 $(k+1)m>N$ 份，矛盾。若 $U=L$，则 $D=1$、$C_v<1$，每份的保障区间均为空。若 $S=1$ 或 $v>1/4$，峰值 $P(x)\le1/4$ 已排除更高目标。证毕。

**反向算样品数。** 对 $0<v\le1/4$ 和 $U>L$，若 $C_v\le1$，任何有限样品数都无法保障 $v$；若 $C_v>1$，最少需要 $m\lceil\log R/\log C_v\rceil$ 份。$U=L$ 时，$C_v\ge1$ 恰需 $m$ 份，否则不可行。这个式子由上述同一几何构造和见证计数得到。

## 批次例子

设 $L=1, U=8$（每小时），计时倍率为 $[0.8,1.2]$，至多丢一份。六份和七份都有 $k=3,D=2,S=3$。根满足 $z^3+z=1$，最佳保证为 **21.6756571951%**。在 **0.11945159、0.23890318、0.47780636 小时**各淬停两份。三个时刻分别保障速率区间 $[4,8]$、$[2,4]$、$[1,2]$；如有第七份，把它放在任一时刻即可。所列小数仅供安排，精确的理论时间由公式给出。

**若规格是 22%，最少必须用八份。** 七份的上界已严格低于 22%。八份时甚至可以采用有理数时刻：在 $t_i=\tfrac12(\tfrac59)^i$ 小时、$i=0,1,2,3$ 各放两份。第 $i$ 个区间 $[(9/5)^i,(9/5)^{i+1}]$ 的实际暴露都位于 $[2/5,27/25]$。$(9/5)^4>8$，两个暴露端点的收率都严格超过 $11/50$。`verify.py` 用有理数 Taylor 余项界核准这两个严格不等式，内部点由二次式的单峰性保证。

## 运行及核验范围

从本目录运行以下命令。设计器仅需 Python 标准库；核验另需 `z3-solver==4.15.4.0` 和 Lean 4.28.0 标准库。求解器记录在 [verification.txt](verification.txt)，Lean 公理审计在 [lean-audit.txt](lean-audit.txt)。

```sh
python design.py --samples 7 --failures 1 --rates 1 8 --timing 0.8 1.2
python verify.py
cd ../lean
lean ProcessCover.lean
```

Lean 证明任意样品数的见证计数下界 `strict_target_impossible`、相邻区间覆盖 `grid_covers`、二次收率的精确超水平集 `yield_superlevel` 和三次方程端点等式。Z3 对实数检查相应代数条件、例子的时间误差端点、唯一根与收率界，并分别检查 6、7、8 份样品的见证计数。ODE 积分、指数单调性和对数坐标变换由上文数学证明显式连接。设计器给出浮点近似，22% 的示例另有精确有理数证书。

对证书中的 $x>0$，Taylor 定理给出 $T_{17}(-x)<e^{-x}<T_{18}(-x)$，因为指数函数的各阶导数均为正，余项的符号由 $(-x)^{n+1}$ 决定。脚本检查下界为正、上界小于一，用 $T_{17}(-x)(1-T_{18}(-x))$ 严格下界化中间体收率。

## English result

Consider $A\to B\to C$ with rates $\lambda,r\lambda$, where $L\le\lambda\le U$ and $0<r\le2$. A nominal quench $t_i$ can occur anywhere in $[q_-t_i,q_+t_i]$ independently for each aliquot. Up to $f$ of $N$ aliquots can be discarded. For the highest intermediate fraction among survivors, the minimax guarantee is $z(1-z)$, where $z+z^{JD}=1$, $J=q_+/q_-$, $D=(U/L)^{1/k}$ and $k=\lfloor N/(f+1)\rfloor$. Use $f+1$ replicates at each time $(-\log z)/(q_-LD^i)$ for $i=0,\ldots,k-1$.

The loss rate $r=2$ is worst at every exposure. The quadratic yield in the survival variable converts the threshold to an interval of acceptable rates. Improving the target makes that interval too narrow to meet two of the $k+1$ geometric witness rates. Each witness requires $f+1$ distinct protected aliquots, exceeding the sample budget. For an eightfold range of rates, ±20% timing jitter and one discarded aliquot, six or seven samples guarantee 21.6756571951%. Eight samples are necessary and sufficient for a 22% specification.

## Sources and scope

The consecutive first-order model and formation of intermediates are standard reaction engineering. The contribution presented here is the model-specific minimax allocation with arbitrary aliquot erasures, distinct timing perturbations and a matching lower bound. This is a theoretical design for preassigned times, instantaneous quenching and a relative loss-rate cap of two. An empirical campaign should check that these assumptions and units describe its batch. Correlated timing errors, adaptive sampling, non-instantaneous quenching and total recovered mass define different optimization problems. Research priority and experimental performance have not been established.

The Michigan reactor-design lecture on multiple reactions formulates this batch model and the objective of maximizing the amount of intermediate B, pp. 22–25, including the example $k_2=2k_1$. Khuller, Pless and Sussmann (2000) study fault-tolerant $K$-center problems in which each demand must have several nearby facilities. The quench model reduces in log-rate coordinates to a continuous interval with constant-width coverage, allowing the exact packing argument above. [Michigan lecture, pp. 22–25](https://websites.umich.edu/~elements/7e/powerpoints/2022lectures/Lecture%2012-Multiple%20reactions.pdf#page=22) · [Khuller, Pless and Sussmann, Theoretical Computer Science 242](https://doi.org/10.1016/S0304-3975(98)00222-9)
