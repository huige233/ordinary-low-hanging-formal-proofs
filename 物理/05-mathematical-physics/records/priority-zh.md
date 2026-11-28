# 七项数学物理结果的首创性核查

核查截至 2026 年 11 月 28 日，对象为原仓库 `huige233/lean-physics-studies` 的提交 `cadb024eb13170b71b9004da2b025dae66f8208c`。原提交已保存在本仓库历史中，正文中的证明和记录链接指向迁入后的数学物理专题。在核对的公开文献中，**固定 Ising 条带的同配分函数构造与单端反演**是最强的原创候选，其次是**多相时钟在最短时序上的翻转极值**。七项均没有足以确认全球首创的证据。对于十二层链和 Werner 锐界，可以给出更确定的判断，因为能写出从早期文献到仓库结果的具体推导。[所核查的提交](https://github.com/huige233/ordinary-low-hanging-formal-proofs/commit/cadb024eb13170b71b9004da2b025dae66f8208c)

| 后续课题 | 最值得单列的命题 | 查新判断 |
| --- | --- | --- |
| 三面高 Ising 条带 | 每个奇宽有指数多个几何不等价的碰撞对。固定耦合点的七个单端精确比值可恢复未知宽度与全部面挫折 | 两条全宽定理都未定位同题先例。已查的同谱图、转子构造和平面 Ising 逆问题均有具体的适用条件差异 |
| 共同三次漂移的多相时钟 | 在各自最短长度，所有正偶数相均恰需 10 次翻转。奇数相数 $q\ge3$ 的最小统一预算为 18，由十一相取到 | 未定位上述多相极值定理的先例。单相长度与单相最短字早已发表，部分多相长度由经典构造即可解释 |
| Werner 七位置支撑 | 给定三条匹配码字、七个允许振幅和加权跨边能量，求秩至多二时的锐比值 | 三支标量公式、内部四次根和内部满支撑取等解的存在，可由已知矩阵理论加上物理归约推出。具体的 Werner 应用、显式取等矩阵及其形式化仍可作为贡献候选 |

## 一、Ising 条带的两个候选定理

条带高三个方格面，自由边界、零场。每个面的挫折是其四条键的符号乘积。固定底图后，这些面符号完整标识顶点自旋翻转的规范等价类。因此在同一个矩形上比较不同挫折字，已经排除了仅改变规范产生的简并。[模型与规范代表](strip-followup.md) · [Langfeld 等的自由边界模型](https://arxiv.org/abs/1012.3699)

**碰撞。** 给定长为 $k$ 的任意三位列字 $U$，把列序反转并逐列上下反射，记为 $U^\dagger$。两个宽 $2k+3$ 的条带 $U[6,3,1]U^\dagger$ 和 $U[6,6,1]U^\dagger$ 在水平、竖直两个独立变量上具有完全相同的配分多项式。所有填充给出至少 $8^k$ 对，涉及的 $2\cdot8^k$ 个几何轨道互不重合。这个计数允许不同的对具有相同或不同的多项式。宽三的方阵另核过包含转置的八种对称。[同谱恒等式](../lean/Frontiers/IsingStrip.lean#L187) · [方阵对称](../lean/Frontiers/IsingStrip.lean#L251) · [轨道单射](../lean/Frontiers/IsingStrip.lean#L263)

**反演。** 在 $(\tanh K_h,\tanh K_v)=(3/4,1/4)$，向有标记的右端分别追加八种已知面挫折列。取其中零挫折列为基准，另外七个配分函数与它的精确比值共同确定原条带宽度和每个面挫折。证明先用八个符号字符分离各边界分量，再利用缩放后的分量均为 $1\pmod 3$ 逐列剥离，并识别空条带。它要求能控制新增列的三个面挫折。最少需要几种干预、有限精度下能恢复多宽，仍待确定。Lean 的入口是面子集展开，顶点自旋和到该展开的高温推导见专题。[七比值定理](../lean/Frontiers/IsingStrip.lean#L536) · [物理模型与测量协议](strip-followup.md)

下列先例最接近这两条定理。

- Andrén 与 Markström 的引理 6.1、定理 6.4 构造了任意多个非同构且具有相同 Ising 多项式的图。其构造改变无符号底图，两个变量对应能量与磁化。Tutte 转子及相应 Ising 转子的替换对符合拼接条件的外围普遍成立。本例的两个定向核心可被单列右附区分，碰撞证明使用成对镜像的外围。这个差别排除了在同一接口直接套用上述替换的解释。[Andrén–Markström，§6](https://doi.org/10.1016/j.dam.2009.02.021) · [Tutte，1974](https://doi.org/10.1016/0095-8956(74)90060-4)
- 带符号拟阵多项式早已包含各向异性 Ising 配分函数。若某个边置换同时保持每个环状边集及其符号，就也保持六阶逐键响应的平方和。两核心这个量分别为 32、64，因此仅用这种保持符号的环空间重标无法解释该碰撞。[Schwärzler–Welsh，1993](https://doi.org/10.1017/S0305004100075812) · [Whitney 的二同构](https://doi.org/10.2307/2371127) · [响应定义与整数值](ising-prior.md)
- Galashin 与 Pylyavskyy 的定理 3.17、3.20 从给定约化平面网络的全边界两点相关矩阵恢复正耦合。Elmaazouz 与 George 给出同类问题的非递归解。Gori 与 Trombettoni 研究从相关函数恢复平移不变链及梯子的耦合。三者均未给出上面的带负键、未知宽度、单侧七比值协议。[Galashin–Pylyavskyy](https://arxiv.org/abs/1807.03282) · [Elmaazouz–George](https://arxiv.org/abs/2606.15082) · [Gori–Trombettoni](https://arxiv.org/abs/1109.5529)

宽 4、5、6 的完整双变量多项式碰撞对数分别为 0、13、0，出自独立整数枚举。宽 5 有 5 对超出镜像填充构造。每列翻转三个标记键的四阶恢复公式则是高温展开取单面项的直接推论。[有限普查](followup-check.txt) · [高温展开](https://arxiv.org/abs/1012.3699)

## 二、多相时钟的候选极值

在时刻 $j=r+qk$ 使用符号 $s_j\in\{-1,1\}$。每个相位 $r$ 单独消去截距和一次漂移，所有相位共同消去二次、三次漂移。对应的符号多项式 $P(z)=\sum_j s_jz^j$ 满足 $(z^q-1)^2(z-1)^2\mid P(z)$。翻转数逐一比较实际时间序列中相邻两拍，计入跨轮接缝，起止处无额外脉冲。[物理定义与多项式推导](cubic-followup.md)

Buhler 等表 1 已给出单相完整长度谱 $L_4=16+8\mathbb N_0$。Roth、Siegel 与 Vardy 第 II.C 节已给出最短 16 拍只有 Morse 字和其整体反号，直接数得 10 次翻转。Marcus 与 Siegel 第 IV、VI 节已有有理频率同时谱零及按相位交织的理论。因而单相、谱零表示和交织本身都有先例。[Buhler 等，表 1](https://arxiv.org/abs/1912.03491) · [Roth–Siegel–Vardy，第 1830 页](https://cmrr-star.ucsd.edu/static/pubs/high_order.pdf) · [Marcus–Siegel](https://cmrr-star.ucsd.edu/static/pubs/codes_spectral_nulls.pdf)

在仓库的全相数长度分类中写 $N=4qb$。单相取偶数 $b\ge4$，奇数 $q\ge3$ 取偶数 $b\ge2$，$q\equiv2\pmod4$ 取全部 $b\ge2$，$4\mid q$ 取全部 $b\ge1$。全局四阶谱零已给出 $8\mid N$。偶数相可成对使用经典三阶行及其反号，每行长至少 16 且是 8 的倍数时可复制经典四阶行。较特殊的构件是三相八轮的 $(u,v,u)$，其中 $u=$ `+--++--+`、$v=$ `-+-++-+-`。尚未定位同一混合重数的全长度表，多相翻转数比长度表更能体现额外约束的作用。[Lean 长度定理](../lean/Frontiers/CubicClock.lean#L365)

**最短长度上的极值。** 全部正偶数 $q$ 的最小值都是 10，三相最小值为 12。对所有奇数 $q\ge3$ 有至多 18 次的构造，十一相的 88 拍严格需要 18 次，因此统一预算不能降为 17。十一相下界有连接实际时序与有限可达集的 Lean 内核证书。五、七、九相的最小值分别为 12、15、12，来自精确 Python 计算。逐个奇数相数的通用最小值公式仍待研究。[偶相定理](../lean/Frontiers/CubicClock.lean#L887) · [奇相上界](../lean/Frontiers/CubicSwitchBound.lean#L116) · [十一相下界与达到性](../lean/Frontiers/CubicSwitchBound.lean#L284)

两个整数反例说明，普通单频四阶定理不足以推出上述翻转极值。下列位置表示“已走完多少拍后改变符号”，初始符号均为正。本次单独用 $j=0,\ldots,N-1$ 直接求和核对。

| 总拍数 | 翻转位置 | 核对结果 |
| --- | --- | --- |
| 240 | 22、76、96、102、138、144、164、218 | 只翻转 8 次，全局零至三次矩均为零。240 同时是 30 相和 60 相问题的最短长度，第零相的一次矩却分别为 $-4$、$-2$ |
| 88 | 4、14、25、33、40、48、55、63、74、84 | 只翻转 10 次，全局零至三次矩及全部十一行的零阶矩都为零。然而第零相的一次矩为 $-6$ |

## 三、Werner 七位置锐界如何从旧理论推出

考虑 $W=2I-|\Omega\rangle\langle\Omega|$ 的任意拷贝，三条两两不同的匹配码字允许局部标签重复。令 $a=2^{d_{12}}$、$b=2^{d_{23}}$、$c=2^{d_{31}}$，周长 $P=d_{12}+d_{23}+d_{31}$。七个位置是三个对角元和 $12,21,23,31$ 四条跨边。以下讨论 $E>0$、矩阵秩至多二时的最小 $Q/E$，其中 $Q$ 是 $W^{\otimes m}$ 的期望，$E$ 是按 $a,a,b,c$ 加权的四条跨边模方和，另乘每个固定异标签坐标贡献的公共因子 $2^f$。已查 Werner 文献给出部分迹判据和相关码的非负性，尚未定位逐字给出这一完整优化的论文。[支撑与物理展开](seven-followup.md) · [Costa Rico](https://doi.org/10.1007/s11005-025-01935-y) · [Yan，预印本定理 9.18](https://zenodo.org/records/24114803)

偶周长时，中心项是模方，只留一条跨边便取到 $Q/E=1$。奇周长时，中心振幅经符号变换记为 $\beta_i$，中心项为 $H=2\sum|\beta_i|^2-|\sum\beta_i|^2$，且 $Q=2^fH+E$。取补偿系数 $\rho>0$ 和右核向量 $v$，先考虑 $p_i=|v_i|^2>0$。若跨边权为 $w_{ij}=\rho h_{ij}$，置 $L_i=\sum_{i\to j}p_j/w_{ij}$、$d_i=2+p_i/L_i$。固定右核和中心振幅后，按行作加权柯西取等，$H+\rho E/2^f$ 的最小值为 $\sum_i d_i|\beta_i|^2-|\sum_i\beta_i|^2$。它对所有中心振幅非负等价于 $\sum_i d_i^{-1}\le1$。[仓库中的右核与边能量](seven-followup.md)

写 $A=2/(\rho a),\ B=2/(\rho b),\ C=2/(\rho c)$，令

$$M=\begin{pmatrix}1&A&0\\ A&1&B\\ C&0&1\end{pmatrix},\qquad \psi(p)=\sum_i\frac{p_i}{(Mp)_i}.$$

因 $(Mp)_i=p_i+2L_i$，便有 $\sum_i d_i^{-1}=(3-\psi(p))/2$，所以所求条件是 $\inf_{p>0}\psi(p)\ge1$。Elsner 与 Hadeler 在 §2 命题 1 给出非负不可约矩阵的 Perron 参数化，§3 式 (20)–(21) 联系倒数和与最大谱半径。具体取 $x_i=[p_i/(Mp)_i]/\psi(p)$，则 $\operatorname{diag}(x)Mp=p/\psi(p)$。反向可取正 Perron 向量。由连续性，只须在闭单纯形 $x_i\ge0,\sum x_i=1$ 上检验 $r(\operatorname{diag}(x)M)\le1$。这种写法规避了在边界直接计算 $0/0$ 的问题。[Elsner–Hadeler，2015，§§2–3](https://doi.org/10.1016/j.laa.2014.10.046)

令 $X=\operatorname{diag}(x)$。取 $x=(1/2,1/2,0)$ 得 $A\le1$。这时 $I-XM$ 的一阶主子式为 $1-x_i$，二阶主子式中唯一含双向边的一项为 $x_3+(1-A^2)x_1x_2$，其余都是两个非负对角元的乘积。故只余三阶行列式的非负性需要检验。在单纯形内部，除以 $x_1x_2x_3$ 得

$$\frac1{x_1}+\frac1{x_2}+\frac{1-A^2}{x_3}\ \ge\ 1-A^2+ABC.$$

左侧下确界为 $(2+\sqrt{1-A^2})^2$，正是 Cain 第 76 页引理中的非负权倒数和极值，也可直接用柯西不等式得到。全部主子式非负等价于 $r(XM)\le1$，故精确条件归结为 $A\le1$ 且 $ABC\le4+4\sqrt{1-A^2}$。当 $A=1$，倒数和取 $x_3\downarrow0$ 的极限。这里使用了 Cain 的标量引理。[Cain，1976，第 76 页](https://nvlpubs.nist.gov/nistpubs/jres/80B/jresv80Bn1p75_A1b.pdf)

代回 $a,b,c$，奇周长且 $a^2\le4bc$ 时最优比值为 $1-2/a$。当 $a^2>4bc$ 时最优比值为 $1-\rho$，其中 $2/a<\rho<1/\sqrt{bc}$ 且 $(bc)^2\rho^4-abc\rho^3+1=0$，在该区间根唯一。物理右核有零分量时，若 $p_1,p_2>0,p_3=0$，各 $L_i$ 仍为正。其他边界情形迫使至少一个中心为零，剩余中心项非负。边界支可取右核 $(1,1,0)$，符号归一后的中心为 $(1,1,2)$，两条反向跨边各取 $-1$，即达到阈值。[分支公式与代数根](seven-followup.md)

在内部支的阈值上 $A<1$，倒数和在 $x\propto(1,1,\sqrt{1-A^2})$ 取等，此时 $r(XM)=1$。取正 Perron 向量 $p$，令 $Z_{ii}=\beta_i=d_i^{-1}$，每条允许跨边取 $Z_{ij}=-\beta_i\sqrt{p_i p_j}/(w_{ij}L_i)$。于是 $Z\sqrt p=0$，所有行同时达到柯西等号，七项均非零。由于 $Z_{12}\ne0,\ Z_{32}=0,\ Z_{33}\ne0$，第一行与第三行独立，故秩恰为二。旧论文提供一般判据和标量极值，本次代换给出三支数值和内部等号的存在性。可能的原创贡献集中在**此物理支撑的归约、具体等号矩阵与形式化**。[仓库的另一显式见证及奇周长定理](../lean/Frontiers/WernerSeven.lean#L517)

## 四、原四题逐项结论

| 原课题 | 文献覆盖与剩余候选 |
| --- | --- |
| 共同二次漂移的多相时钟 | 长度谱由经典三阶长度集、逐相位平衡及四拍行分类推出。八轮最少五次翻转由经典三阶下界与每拍重复 $q$ 次的八拍 Morse 字给出。仍可列为候选的是任意 $q$ 时所有五翻转最优时序的分类，只有上述同一行及整体反号。三相 56 解属于有限计数。[经典三阶下界，第 III 节与附录](https://cmrr-star.ucsd.edu/static/pubs/high_order.pdf) · [全相数等号分类](../lean/Frontiers/PulseComb.lean#L578) |
| 十二层周期 Schrödinger 链 | 等迹词对与最短长度有直接先例。指定切口的二分量判别和锐平方距离可从已发表的四层矩阵差推出。固定探针 $S(3),S(4)$ 对各长度 1 至 11 均无轨道碰撞，长度 12 的 224 个轨道只有 223 个迹值，唯一重值为 921597。未定位同一固定探针的完整普查，适合表述为有限证书。[Lawton–Louder–McReynolds，2014 年稿第 20 页](https://arxiv.org/pdf/1312.1261v2) · [2017 年期刊版 §4.3](https://doi.org/10.4171/GGD/393) · [Liu–Qu–Yao，2015 年稿引理 2.6–2.7](https://arxiv.org/pdf/1512.08011v1) |
| 四种有限 Ising 方格 | $2\times2,3\times2,4\times2,3\times3$ 面的轨道数依次为 6、24、76、102。双变量多项式仅在最后一个出现一对歧义，代表编号为 94、118，六阶逐键响应的平方和为 32、64。未定位同样自由边界、变量及轨道商下的有限分类。Derrida 等较早研究的周期或反周期情形按基态能量与简并度分类。[Derrida 等，1978，§4](https://www.phys.ens.fr/~derrida/PAPIERS/1978/vannimenus-pomeau.pdf) · [有限分类与响应](ising-prior.md) |
| Werner 六位置支撑 | 偶周长锐值 1 来自中心模方。奇周长的秩条件给出两组振幅乘积的模相等。Osaka 引理 2.1 证明中的标量不等式与加权算术–几何平均即给 $1-2^{-P/3}$。中心取等模、三边取等加权能量且相位满足行列式约束即可达到。可保留具体码支撑的应用和 Lean 证明。[Osaka，1992，§2](https://doi.org/10.2977/prims/1195167934) · [Choi，1975](https://doi.org/10.1016/0024-3795%2875%2990058-0) · [支撑与取等态](quantum-prior.md) |

十二层链可作逐式核对。令 $P=ABBA,Q=BAAB$，仓库两词是 $P^2Q,PQ^2$，各循环左移九位即为早期文献的两个代表。在仓库固定切口与乘法顺序下，两块都是单位行列式的二阶矩阵，迹相同。Cayley–Hamilton 立即给 $P^2Q-PQ^2=P-Q$。Liu、Qu、Yao 的式 (2.11)–(2.12) 已给四层差的两个系数 $4\lambda E$、$2\lambda(E^2-\lambda^2)$。其站点参数对应 $a=E-\lambda,\ b=E+\lambda$，两部件都是回文，逆序乘法也给出相同的四层块。令 $t=(a+b)/2=E,\ h=(a-b)/2=-\lambda$，输入 $(1,0)^T$ 的**输出差的欧氏范数平方**为 $4h^2[4t^2+(t^2-h^2)^2]$。$h\ne0$ 时恒正。令 $u=t^2\ge0$，最小点为 $u=\max(0,h^2-2)$。这就从已知四层公式推出了二分量可辨识与锐距离。[四层差原文，第 13、15–16 页](https://arxiv.org/pdf/1512.08011v1) · [仓库的固定切口](../lean/Frontiers/FieldTheory.lean#L117)

## 五、证据范围与优先权

- **文献范围。** 检索分别使用物理表述和等价数学表述，包括 `signed co-Ising grid`、`Ising rotor`、`signed matroid`、`planar Ising inverse boundary correlations`、`spectral-null codes minimum sign changes`、`Littlewood simultaneous roots of unity`、`trace equivalent words ABBA BAAB`、`Thue–Morse transfer matrix difference`、`diagonal-type positive maps`、`Perron root simplex reciprocal sum` 及 `Werner matched product codes`。重点对照原始论文、预印本版本、定理假设、观测量和取等条件。未公开稿及未收录于所用索引的文献仍可能含有同题先例。
- **形式化范围。** 所核提交已有 Lean 4.28.0 编译及逐定理公理审计记录，覆盖十个模块、125 条公开定理。本轮沿用这份冻结记录，另核对了文献代换及两条时钟整数反例。公开的 Physlib 和 Ising 形式化项目已有大量物理定理，本轮未定位上述精确命题的公开 Lean 版本。现有证据不足以宣称首次 Lean 形式化。[冻结审计日志](lean-audit.txt) · [Physlib](https://github.com/leanprover-community/physlib) · [公开 Ising 形式化](https://phasetr.github.io/ising-model/)
- **Opus 复审。** 已核实 rui 渠道实际服务模型为 `claude-opus-5-5`。先前三份主审和两份补审阅读源码及数学材料。本次第一份查新推理复审返回 `incomplete`，留下时钟与部分 Ising 意见。随后针对七位置与十二层的补审完整返回，回执分别为 `msg_011ChUWtTkHrbjD2Zqc62zBN` 和 `msg_011ChUXGxhhaamgSRrHwCmEz`。已逐项处理全部主子式、右核零分量、取等矩阵秩及固定切口的疑问。模型审读所给材料，优先权判断的依据是上列原始文献及代换。[原三题的源码复审记录](opus-review/review-zh.md)
- **公开时间。** GitHub 在核查日将原仓库 `huige233/lean-physics-studies` 标为 `private`。冻结提交与远端推送可追溯到 2026 年 11 月 28 日，私有提交时间本身无法证实向公众披露的先后。对两项最强候选，现阶段可辩护的表述是“在截至该日核对的公开文献中，尚未发现相同假设和结论的先例”。[冻结提交](https://github.com/huige233/ordinary-low-hanging-formal-proofs/commit/cadb024eb13170b71b9004da2b025dae66f8208c)
