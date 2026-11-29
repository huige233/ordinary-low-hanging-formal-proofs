# 未知基点标量乘法的并行加减链

[数学分区](../README.md) · [中文论文](paper/paper-zh.pdf) · [English paper](paper/paper-en.pdf) · [首创性核查](records/priority-zh.md) · [Lean 主定理](lean/Chains.lean) · [坐标伴随引理](lean/Chains/Edwards.lean)

给定标量 $n$ 和运行时输入的点 $P$，只从 $P$ 出发计算 $[n]P$。若把轮数固定在理论最小值，点取负能省下多少工作？以 $23P$ 为例。五轮内只做点加最少七次，允许点减则最少六次。下表用整数表示点的倍数，同一格中的结果只能读取前面各轮的点。

| 允许的运算 | 第 1 轮 | 第 2 轮 | 第 3 轮 | 第 4 轮 | 第 5 轮 |
| --- | --- | --- | --- | --- | --- |
| 加 | 2 | 3，4 | 7，8 | 16 | 23 |
| 加、减 | 2 | 4 | 8 | 7，16 | 23 |

第二行在第四轮同时做 `8−1` 和 `8+8`，第五轮做 `16+7`。证明与复算使用整数系数。固定有限群中允许按点阶约化的算法属于另一个成本模型。例如若 $P$ 的阶为 23，目标 $23P$ 已知为单位元。

## 极值定理

取 $2^{k-1}<n\le 2^k$。每轮可读取此前保留的全部结果，允许 $a+b$ 或正差 $a-b$。倍点计一次，取负免费。宽度是同轮的最多运算数，工作量是所有轮的运算数之和。重复计算也计费，最优程序总能删去重复项。由于第 $r$ 轮后每个系数至多为 $2^r$，至少需要 $k$ 轮。下表的构造均只需两个群运算通道，下界对任意宽度成立。

| 参数 | 最小深度 $k$ 下的结果 | Lean 入口 |
| --- | --- | --- |
| $k\ge2$ | 所有目标均有纯加法调度，工作量至多 $2k-2$ | `pure_upper` |
| $k\ge3$ | 加减模型中恰需 $2k-2$ 次当且仅当 $n=2^k-1$。最优程序必须保留 $1$、每层的 $2^i,2^i-1$（$1\le i<k$）及最终目标。放宽到 $k+1$ 轮后，单通道可连续倍点 $k$ 次再减去 $P$ | `highest_iff`、`mersenne_rigid`、`serial_mersenne` |
| $k\ge4$ | 次高工作量 $2k-3$ 恰由 $2^k-2,2^k-3,2^k-5$ 取到。排除这三项和最高项后，其余目标最多用 $2k-4$ 次 | `second_iff`、`signed_upper` |
| $k\ge6$ | 第三高工作量为 $2k-4$，取到它的亏损量 $2^k-n$ 恰为 $4,6,7,9,10,11,13,19,21$。其余未进入前三层的目标至多用 $2k-5$ 次 | `third_iff`、`outside_pair` |
| $3\le j\le k-2$ | 目标 $2^k-1-2^j$ 有工作量至多 $2k-1-j$ 的加减调度 | `signed_single_zero` |
| $k\ge5$ | 对 $2^k-9$，纯加法和加减法的最优工作量分别为 $2k-3$ 和 $2k-4$ | `separation` |
| $k\ge7$ | 对 $2^k-17$，纯加和加减最优工作量分别为 $2k-3$ 和 $2k-5$，恰差两门。首例 $111P$ 为十一门与九门 | `separation_seventeen` |
| $k=6$ | 对 $47P$，纯加最优值为八门，加减最优值为七门 | `forty_seven` |

$k=2$ 时，$3P$ 和 $4P$ 都恰需两次运算。最高项集合的唯一性从 $k=3$ 开始。上述工作量以抽象群操作计数，实际运行时间还取决于坐标公式、域运算和硬件。

## 证明如何连接到点运算

- [运行模型](lean/Chains/Model.lean)记录每轮开始时的系数、通道上限和累计成本。[群上的解释](lean/Chains/Group.lean)证明每个合法整数运算在任意加法交换群中都可对 $[a]P,[b]P$ 执行，基点可以在运行时给定。
- [下界](lean/Chains/Deficit.lean)从目标 $2^{r+1}-d$ 倒推。当 $1\le d\le9$ 且 $r\ge4$ 时，该目标超过 $2^r$，最后一步只能相加。父节点的亏损量 $i,j$ 满足 $i+j=d$。在归纳层，两父节点不同时，上一轮至少付两次成本。[小深度证书](lean/Chains/Small.lean)为最初四层的每对系数提供下界。每格占三位，按两个系数的行列顺序打包。Lean 枚举所有继承、相加和正差来源，检查每一层的下界。
- 对亏损 $17$ 或 $21$，第五轮仍可能复用旧系数或做减法。[有限搜索](lean/Chains/JointSearch.lean)覆盖至多七门的五轮前缀，给出第六轮单个目标和两目标同时出现的下界。[起点证书](lean/Chains/JointBase.lean)逐项交给内核核验。[联合归纳](lean/Chains/Joint.lean)利用四个父亏损中仍有一对满足同一成本下界的事实，证明此后每增加一轮至少多付两门。
- [上界](lean/Chains/Upper.lean)在构造目标时保留当前的 $2^rP$，最后一轮可删去多余的倍点。[刚性证明](lean/Chains/Rigidity.lean)利用 $2^{r+1}-1$ 的唯一无序父对 $\{2^r,2^r-1\}$ 逐层确定最优程序的系数集合。
- [坐标公式](lean/Chains/Edwards.lean)在任意交换环上处理 $a=-1$ 的扩展 twisted Edwards 坐标。取负为 $(X,Y,Z,T)\mapsto(-X,Y,Z,-T)$。Lean 证明取负保持两条坐标方程，并验证加、减的仿射分式交叉相乘恒等式及输出的 $XY=ZT$。在域上读取仿射坐标须满足相应分母可逆。按加减和固定常数缩放免费计，两层各含四个相互独立的可变乘积，一次群操作可用四个域乘法器执行。两次并行群操作共享这两层时需提供八个乘积槽。公式取自 [Explicit-Formulas Database 的 add-2008-hwcd-3](https://www.hyperelliptic.org/EFD/g1p/auto-twisted-extended-1.html#addition-add-2008-hwcd-3)。

## 论文与首创性核查

两版论文给出最高三层的分类、两个分离族、$47$ 的逐轮构造及任意宽度的归纳下界。在核查的文献中，$47$ 的顺序最优值 $(8,7)$ 和第三层首例中的四个八门下界均有记录；对 $2^k-17$ 的一般二门差及第三层的九族充要条件，尚未定位到同题全参数定理。[中文 TeX](paper/paper-zh.tex) · [English TeX](paper/paper-en.tex) · [共用参考文献](paper/references.bib) · [文献对照与推论](records/priority-zh.md)

## 复现

从本专题目录运行。Lean 固定为 4.28.0，只用标准发行版。Python 脚本只用标准库。

```powershell
cd lean
lake build
lake env lean Audit.lean
cd ..
python scripts/check_chains.py
python scripts/check_edwards.py
```

[加减链脚本](scripts/check_chains.py)独立枚举前四轮的可达集合，第五轮允许目标集合中的一部分沿用旧值。随后倒推完整的父节点集合，共享父节点只收费一次。纯加、加减两种模式及宽度二、无限宽两种设置均覆盖 $2\le n\le32$，另查深度 5 至 10 的亏损 $1,2,3,5,9$ 和深度 6 至 10 的亏损 $17$。对加减模型，在深度 6 至 10 核对亏损 $0$ 至 $31$ 的第三层，包含完整六轮区间。无限宽复算另逐项核对父对表在深度六的下界和归纳封闭性。[坐标脚本](scripts/check_edwards.py)在 $\mathbb F_{17}$、$d=3$ 的曲线上核对 512 次有符号点加。[公理审计](lean/Audit.lean)列出 17 项定理的传递公理依赖。首次编译时，五轮前缀的有限证书会占用几分钟。

在专题目录中运行以下命令，使用与其他数学专题相同的 TeX 模板及字体包重建双语论文。

```powershell
cd paper
tectonic -X compile --bundle https://data1b.fullyjustified.net/tlextras-2022.0r0.tar paper-zh.tex
tectonic -X compile --bundle https://data1b.fullyjustified.net/tlextras-2022.0r0.tar paper-en.tex
```
