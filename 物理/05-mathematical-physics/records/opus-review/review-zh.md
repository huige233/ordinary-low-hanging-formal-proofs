# 三个物理后续课题的 Opus 5.5 复核

2026-11-28，审查对象为原仓库 `huige233/lean-physics-studies` 的提交 `cadb024eb13170b71b9004da2b025dae66f8208c`。该提交现保存在本仓库的历史中。rui 渠道的 `claude-opus-5-5` 分题阅读了该提交的源码与研究记录。三份主审意见均未发现足以推翻主定理的数学错误。下列结论区分了 Lean 实际检查的命题、物理模型的解释以及有限计算。[审查提交](https://github.com/huige233/ordinary-low-hanging-formal-proofs/commit/cadb024eb13170b71b9004da2b025dae66f8208c)

## 1. 共同三次漂移的多相时钟

Lean 给出了理想离散符号控制模型的全部正可行长度。对奇数相数 $q\ge3$，每相八轮有至多翻转 18 次的构造。十一相、八轮恰需 18 次，所以这个统一上界取到。次数按实际时序的 $N-1$ 对相邻采样计算。Opus 复算构造时得到 16 次相位间翻转和 2 次跨轮翻转。下界证明中，每个至多翻转 17 次的可行解都必须让可达得分的位集合置上第 11000 位，内核排除了这一位。[十一相下界的内核证书](../../lean/Frontiers/CubicSwitchBound.lean#L257)

本地另按实际时刻直接累加平方矩和立方矩，十一相翻转不超过 17 次的解有 0 条，恰翻转 18 次的解有 30 条，整体反号分别计数。**18 的最优性**有 Lean 证明。**30 条的计数**来自精确枚举。主审手算有一句遗漏了 $b$ 为奇数的条件。专题、Lean 和专项补审均给出正确条件。对长度 $4b$ 的平衡行，$q,b$ 都为奇数时，才得到每行立方约束余数为 6 的模 12 障碍。Lean 对漂移系数采用整数，推广到实系数使用相位对系数的线性。[主审原文](cubic-review.md) · [时钟依赖补审](clock-dependencies-review.md) · [长度与计数的原始说明](../cubic-followup.md#为什么只有这些长度)

## 2. 三面高 Ising 条带

自由边界、零外场的条带在宽度 $2k+3$ 时有至少 $8^k$ 对几何不等价、双变量配分多项式完全相同的挫折构型，各对所用的几何轨道互不重合。这个同谱恒等式保留两个独立变量。反演定理才使用固定耦合点 $(\tanh K_h,\tanh K_v)=(3/4,1/4)$。在标记右端分别加上八种已知面挫折列，七个精确比值唯一确定原条带长度及全部有向面挫折。[全参数同谱](../../lean/Frontiers/IsingStrip.lean#L187) · [固定耦合点反演](../../lean/Frontiers/IsingStrip.lean#L536)

空条带的前两个缩放读数，Opus 算得 $R_0=1165216$、$R_1=1084000$。本地直接从顶点自旋求和得到相同的比值 $R_1/R_0=33875/36413$。Lean 验证了面子集展开、转移递推及反演。原始自旋配分函数化为面子集展开的高温展开与规范化，在专题中给出数学推导。反演要求能控制新增列的三个**面挫折**，原文已写明这个实验条件。有限精度及测量噪声下的稳定性仍是开放问题。另一种四阶响应只需取得特定系数 $[x^2y^2]P$，例如由原点的混合导数取得。宽 4、5、6 的同谱对数 0、13、0 来自有限整数枚举。[主审原文](strip-review.md) · [实验协议](../strip-followup.md#从八次右端干预恢复未知宽度与面挫折)

Opus 在主审中还尝试以反对称矩阵另证同谱。按报告自身的基底与符号约定，其中的 $(D_3-D_6)J$ 包含一个整体因子 $-2x^2$，报告第一个变形漏写了这一因子。补回后，反对称二次型仍为零。仓库的 `core_interference` 直接验证完整二次式，独立于该替代推导。[原始恒等式](../../lean/Frontiers/IsingStrip.lean#L178)

## 3. Werner 七位置支撑

对任意拷贝数、指定匹配码及七个允许的振幅位置，固定码的最小 $Q/E$ 有三种分支，前提为施密特秩至多二且 $E>0$。Lean 的 `OptimalRatio` 同时给出下界和取等见证。单份码的矩阵 $C=((1,1,0),(1,1,0),(0,0,2))$ 有秩二，$Q=2\|C\|_F^2-|\mathrm{tr}\,C|^2=16-16=0$，$E=4$。它和七位置非负性共同确定跨码的最优统一下界系数为 0。本地直接乘局部张量矩阵元也得到 $(Q,E)=(0,4)$，在距离 $(3,1,3)$ 上得到 $(12,16)$。[分段锐界](../../lean/Frontiers/WernerSeven.lean#L517) · [单份取等例](../../lean/Frontiers/WernerSeven.lean#L589)

内部支的四次根在指定区间 $2/a<\rho<1/\sqrt{bc}$ 唯一。以距离 $(4,1,4)$ 为例，四次式为 $1024\rho^4-512\rho^3+1$，它在 $(0.4,0.5)$ 另有一个正根。区间下限直接来自 Lean 所用的根条件。令 $U=bc\rho^2\in(0,1)$，则 $(a\rho-2)U=(1-U)^2>0$。形式化把复振幅表示为标量对，把秩约束写成存在非零右核，并在标量域上显式假设序完备性和平方根存在。与通常的实数、复 Hilbert 空间和施密特秩的对应仍由数学解释给出。一般支撑的 Werner 态蒸馏问题仍然开放。[主审原文](seven-review.md) · [根的定义](../../lean/Frontiers/SevenThreshold.lean#L35)

专项补审逐项追到 `localEntry`、`cycle_expansion` 和 `seven_expansion`。取两个对齐坐标，三个码字在两处的标签依次为 $(0,0,1)$、$(0,1,1)$。第 1、2 个中心之间的矩阵元为 $-1$。当相应振幅为 $1+i$ 与 $1$ 时，两项交叉贡献合计 $-2$，与内核所用的实二次型一致。[量子依赖补审](quantum-dependencies-review.md) · [三环展开](../../lean/Frontiers/Quantum.lean#L161)

## Lean 复验与优先权

本地使用 Lean 4.28.0，对与冻结提交逐字节一致的源码及构建配置执行 `lake build` 与 `lake env lean -DwarningAsError=true Audit.lean`。本轮复用构建缓存，构建及审计均退出 0。公理依赖审计覆盖原仓库的 10 个模块、125 个公开定理，采用 `propext`、`Classical.choice`、`Quot.sound` 白名单。[构建日志](lake-build.txt) · [逐定理审计日志](lake-audit.txt)

单相时钟的长度谱已有 Buhler 等的直接先例。三项更窄命题的全球优先权仍未确定。本轮 Opus 审读提交内容，没有开展新的文献检索。[专题查新记录](../research.md) · [Buhler 等](https://doi.org/10.1090/mcom/3612)

## 模型调用记录

三份主审和两份补审的响应 ID 已逐一与本机网关的调用记录匹配。五份记录均显示 `provider=rui3`、`served_model=claude-opus-5-5`、`handed_on=false`、HTTP 200，响应均为 `completed`。各回执含响应 ID、输入材料的 SHA-256、提交哈希与 token 用量。[时钟主审](cubic-metadata.json) · [条带主审](strip-metadata.json) · [七位置主审](seven-metadata.json) · [时钟补审](clock-dependencies-metadata.json) · [量子补审](quantum-dependencies-metadata.json)
