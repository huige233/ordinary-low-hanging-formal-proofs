# 四个数学物理逆问题与极值问题

[English](README.en.md) · [中文论文](paper/paper-zh.pdf) · [English paper](paper/paper-en.pdf) · [复现指南](REPRODUCE.md) · [查新记录](records/research.md)

一次边界读数能分开两个周期谱完全相同的层堆吗？知道一个自旋玻璃在所有横纵耦合下的配分函数，能还原每个面的挫折吗？这两道逆问题各有不同答案。另两题分别求出数字退相干控制的最短长度和 Werner 六环支撑的锐界。每题有单独的 Lean 模块、独立算例和文献对照。

| 课题 | 已证明的结论 | 证据 |
| --- | --- | --- |
| 多相时钟的退相干控制 | 对任意 $q\ge1$，正可行长度恰为 $4qb$（$b\ge2$），偶数 $q$ 另有 $4q$。八轮时最少翻转五次，只有一对互为反号的最优解。三相 24 拍共有 56 个解。 | [Lean](lean/Frontiers/PulseComb.lean) · [查新](records/pulse-prior.md) |
| 周期 Schrödinger 层堆 | 单一迹探针在 12 层的 224 个旋转、反转轨道中只混淆已知的一对。对这两堆固定切口，在两势不同时，同一边界输入的双分量输出在每个实能量都能区分它们，并有可取等的最小平方距离公式。 | [Lean](lean/Frontiers/FieldTheory.lean) · [查新](records/field-prior.md) |
| 二维 ±J Ising 挫折反演 | 双变量配分多项式区分 $2\times2,3\times2,4\times2$ 的全部挫折轨道。$3\times3$ 上只用三组系数就能把 102 个轨道分到仅剩一对歧义。该对完整多项式也相同，24 条边各自响应的平方和分别为 32 和 64。尺寸按面数计。 | [Lean](lean/Frontiers/StatMech.lean) · [查新](records/ising-prior.md) |
| Werner 端点的六环支撑 | 任意拷贝数下，设三个匹配码字的两两汉明距离之和为 $s$。在支撑限于指定六个位置、施密特秩至多二且交叉边加权能量为正的态中，期望值与边能量的最小比在 $s$ 偶时为 $1$，在 $s$ 奇时为 $1-2^{-s/3}$。单份三能级例子取到全局最小值 $1/2$。 | [Lean](lean/Frontiers/Quantum.lean) · [查新](records/quantum-prior.md) |

## 两个可以手算的读数

三相最优时序在第 3、9、12、15、21 拍之后翻转。三个相位上的符号行都是 `+--+-++-`，各行的零阶、一次和二次矩均为零，故独立相位偏移、独立线性漂移和共同二次漂移都被抵消。[累积相位模型与任意相数最优性](lean/Frontiers/PulseComb.lean)

对字串 `011001101001` 和 `011010011001`，取半势差 $h=1$，能量取在两势的中点。两堆的 Floquet 多项式相同，输入 $(1,0)$ 的两个输出之差却为 $(0,2)$。平方间距 4 是这一对比度下所有能量中的最小值。[矩阵差与分段锐界](lean/Frontiers/FieldTheory.lean)

## 证明与复现

四题均已在 Lean 4.28.0 下单独构建并通过。公理审计逐项检查了 68 条公开定理；按表中顺序分别为 13、13、17、25 条。四个独立 Python 程序另用多项式除法、格点自旋枚举和矩阵计算核对结果。[公理审计](records/lean-audit.txt) · [独立算例](records/numerical-check.txt) · [运行方法](REPRODUCE.md)

```sh
cd lean
lake build
lake env lean -DwarningAsError=true Audit.lean
```

单相谱零码、12 层等迹字串、Ising 规范对称及 Choi 循环不等式均有可查先例。加强命题的全球首创性尚未确认。用户选定研究目标，AI 完成推导、形式化、写作及计算。稿件尚未经同行评审。[逐项文献和后续选题](records/research.md) · [双语 LaTeX 与参考文献](paper)
