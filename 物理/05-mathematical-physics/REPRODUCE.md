# 复现指南 / Reproduction guide

从仓库根目录进入本专题。每个独立代码段都以这个目录为起点，除非该段另有说明。From the repository root, enter the study directory. Start each independent command block here unless it specifies another directory.

```sh
cd 物理/05-mathematical-physics
```

## Lean 证明 / Formal proofs

使用 Lean 4.28.0 及随附的 Lake。可通过 Elan 读取仓库的工具链文件，也可直接把官方发布包的 `bin` 放进 `PATH`。工程仅使用 Lean 自带的库，Lake 将警告视为错误。[工具链](lean/lean-toolchain) · [构建配置](lean/lakefile.toml) · [Lean 4.28.0](https://github.com/leanprover/lean4/releases/tag/v4.28.0)

```sh
cd lean
lake build Frontiers.PulseComb
lake build Frontiers.FieldTheory
lake build Frontiers.StatMech
lake build Frontiers.Quantum
lake build Frontiers.CubicClock
lake build Frontiers.CubicSwitchBound
lake build Frontiers.IsingStrip
lake build Frontiers.StripResponse
lake build Frontiers.SevenThreshold
lake build Frontiers.WernerSeven
lake build
lake env lean -DwarningAsError=true Audit.lean
```

十个模块可分别构建。三项后续各有两个模块，分别是 `CubicClock` 与 `CubicSwitchBound`、`IsingStrip` 与 `StripResponse`、`SevenThreshold` 与 `WernerSeven`。`lake build` 构建合并入口。审计从各模块公开的 `theorem` 声明取得名称，以 `collectAxioms` 递归追踪证明及其私有引理。许可集合为 `propext`、`Classical.choice`、`Quot.sound`。缺失主定理或出现额外公理时，审计失败。有限枚举证书使用 `decide +kernel` 核对。The transcript gives the compiler version, the exit status for each module, and the axioms of all 125 public theorems. [Audit](lean/Audit.lean) · [完整审计 / Full transcript](records/lean-audit.txt)

以下命令检查证明源码中的占位符，依次执行十个模块构建、合并构建及公理审计。Run it from the study directory with Lean and Lake on `PATH`. [Runner](scripts/verify_lean.py)

```sh
python -X utf8 -B scripts/verify_lean.py
```

## 独立计算 / Independent calculations

使用 Python 3.11 或更高版本的标准库。省略参数运行全部七题，`followups` 只运行三项后续研究，也可逐题选择。The scripts check the reported counts, identities and rational error bounds with exact arithmetic. [Runner](scripts/verify.py) · [原四题 / Original studies](records/numerical-check.txt) · [三项后续 / Follow-ups](records/followup-check.txt)

```sh
python -X utf8 -B scripts/verify.py
python -X utf8 -B scripts/verify.py pulse
python -X utf8 -B scripts/verify.py field
python -X utf8 -B scripts/verify.py ising
python -X utf8 -B scripts/verify.py quantum
python -X utf8 -B scripts/verify.py cubic
python -X utf8 -B scripts/verify.py strip
python -X utf8 -B scripts/verify.py seven
python -X utf8 -B scripts/verify.py followups
```

| 参数 | 独立计算 | 可核对的读数 |
| --- | --- | --- |
| `pulse` | 对 $P(z)$ 依次除以 $z^q-1,z^q-1,z-1$，并逐拍计数翻转 | $q=1,2,3,4$ 的八轮解数分别为 2、10、56、370，各有两个五次翻转最优解。[代码](scripts/verify_pulse.py) |
| `field` | 单站递推、12 站闭链 Hamiltonian 的无分数消元、词的二面轨道 | 长度 0–12 的 8,191 个词，156 个周期／反周期行列式和 168 个精确开链响应。[代码](scripts/verify_field.py) |
| `ising` | 从各顶点的原始自旋赋值统计横纵能量，并逐条反转键的符号 | $3\times3$ 的 102 个面挫折轨道各统计 65,536 个自旋态；同谱对的响应平方和为 32、64。[代码](scripts/verify_ising.py) |
| `quantum` | 通过系数矩阵各子集的部分迹计算张量期望 | 192 次核对外另有四组见证，包括四拷贝、距离 $(1,4,4)$ 时的 $Q/E=21/24=7/8$。[代码](scripts/verify_quantum.py) |
| `cubic` | 整数多项式长除核对时序，动态规划计算最短时序的总数、最少翻转数和最优解数 | $q=1,\ldots,11$ 各自的最优成本为 10、10、12、10、12、10、15、10、12、10、18。十一相共有 4,076,884 条可行时序，其中 30 条最优。[代码](scripts/verify_cubic.py) |
| `strip` | 枚举矩形轨道，以原始自旋联合能谱核对全部候选碰撞，再从精确配分函数比值反演 | 宽 4、5、6 有 0、13、0 对同谱轨道。从七个比值成功复原宽 0、3、17、32 的样本，解码器不接收宽度。[代码](scripts/verify_strip.py) |
| `seven` | 对七组匹配码计算 119 次精确部分迹，并检验取等矩阵与内部根的有理区间 | 单份取到 $Q=0,E=4$；两组内部支的有理秩二见证与理论最优值的差均小于 $10^{-20}$。[代码](scripts/verify_seven.py) |

逐题记录还给出物理模型到 Lean 输入的推导。Ising 条带的形式化从面集高温多项式出发，独立计算从原始自旋出发。七位置 Werner 定理量化秩至多二复系数块，标量域假设明确列出序完备性和非负元平方根的存在。[物理输入与先例](records/research.md) · [条带模型](records/strip-followup.md) · [七位置取等构造](records/seven-followup.md)

## 双语论文 / Papers

两份论文共用 TeX 导言和 BibTeX 文献表。每份八页，第 5–7 节为三项后续研究。PDF 使用 Tectonic `0.17.0+20260731`、环境变量 `SOURCE_DATE_EPOCH=1795824000` 和下列资源包的本地子集离线编译。首次执行下列命令时可按需下载宏包与字体。Both typeset papers and their editable sources are included. [中文 PDF](paper/paper-zh.pdf) · [中文 TeX](paper/paper-zh.tex) · [English PDF](paper/paper-en.pdf) · [English TeX](paper/paper-en.tex) · [导言](paper/preamble.tex) · [文献](paper/references.bib)

```sh
cd paper
export SOURCE_DATE_EPOCH=1795824000
tectonic -X compile --bundle https://data1b.fullyjustified.net/tlextras-2022.0r0.tar paper-en.tex
tectonic -X compile --bundle https://data1b.fullyjustified.net/tlextras-2022.0r0.tar paper-zh.tex
```

发布版中文 PDF 还为 Fandol 宋体的常规体和粗体嵌入了 Unicode 映射，便于搜索、复制和提取中文。在 `paper/` 内对刚编译的文件执行下列命令即可生成带映射的版本。The helper verifies the SHA-256 of Adobe’s character map before attaching it to the two Song fonts. [映射脚本 / Helper](scripts/embed_zh_cmap.py) · [Adobe 字符映射 / CMap](https://github.com/adobe-type-tools/mapping-resources-pdf/blob/8c278562ebac7334d842723b6508d613d6019637/pdf2unicode/Adobe-GB1-UCS2)

```sh
python -m pip install PyMuPDF
curl -fsSL https://raw.githubusercontent.com/adobe-type-tools/mapping-resources-pdf/8c278562ebac7334d842723b6508d613d6019637/pdf2unicode/Adobe-GB1-UCS2 -o Adobe-GB1-UCS2
python ../scripts/embed_zh_cmap.py paper-zh.pdf paper-zh-searchable.pdf Adobe-GB1-UCS2
```
