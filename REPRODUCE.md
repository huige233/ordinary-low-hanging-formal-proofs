# 复现指南 / Reproduction guide

各段命令均从仓库根目录开始。Each section starts at the repository root.

## Lean 证明 / Formal proofs

使用 Lean 4.28.0 及随附的 Lake。可通过 Elan 读取仓库的工具链文件，也可直接把官方发布包的 `bin` 放进 `PATH`。工程仅使用 Lean 自带的库，Lake 将警告视为错误。[工具链](lean/lean-toolchain) · [构建配置](lean/lakefile.toml) · [Lean 4.28.0](https://github.com/leanprover/lean4/releases/tag/v4.28.0)

```sh
cd lean
lake build Frontiers.PulseComb
lake build Frontiers.FieldTheory
lake build Frontiers.StatMech
lake build Frontiers.Quantum
lake build
lake env lean -DwarningAsError=true Audit.lean
```

前四条构建命令可单独运行。`lake build` 构建合并入口并复用已有构建。审计从各模块的显式公开 `theorem` 声明取得名称，以 Lean 的 `collectAxioms` 递归核对证明和所用私有引理的依赖。许可集合为 `propext`、`Classical.choice`、`Quot.sound`。本次 68 条全部通过，其中 PulseComb 13 条、FieldTheory 13 条、StatMech 17 条、Quantum 25 条。缺失主定理或出现额外公理时，审计失败。`decide +kernel` 用 Lean 内核做有限计算。The finite searches are checked in the kernel. Their inputs, including any search hints, are part of the Lean sources. [Audit](lean/Audit.lean) · [Versions, exit statuses and per-theorem dependencies](records/lean-audit.txt)

也可运行下列命令，依次检查项目证明源码中有无占位符、执行四个单独构建、合并构建及公理审计。The command reproduces the full verification transcript with Lean and Lake on `PATH`. [Runner](scripts/verify_lean.py)

```sh
python -X utf8 -B scripts/verify_lean.py
```

## 独立计算 / Independent calculations

使用 Python 3.11 或更高版本的标准库。每个课题均可单独运行，省略题名会运行全部四个程序。脚本以整数或精确分数运算。All checks use exact arithmetic. The log records the Python version and the observed results. [Runner](scripts/verify.py) · [Output](records/numerical-check.txt)

```sh
python -X utf8 -B scripts/verify.py
python -X utf8 -B scripts/verify.py pulse
python -X utf8 -B scripts/verify.py field
python -X utf8 -B scripts/verify.py ising
python -X utf8 -B scripts/verify.py quantum
```

| 参数 | 独立计算 | 可核对的读数 |
| --- | --- | --- |
| `pulse` | 对 $P(z)$ 依次除以 $z^q-1,z^q-1,z-1$，并逐拍计数翻转 | $q=1,2,3,4$ 的八轮解数分别为 2、10、56、370，各有两个五次翻转最优解。[代码](scripts/verify_pulse.py) |
| `field` | 单站递推、12 站闭链 Hamiltonian 的无分数消元、词的二面轨道 | 长度 0–12 的 8,191 个词，156 个周期／反周期行列式和 168 个精确开链响应。[代码](scripts/verify_field.py) |
| `ising` | 从各顶点的原始自旋赋值统计横纵能量，并逐条反转键的符号 | $3\times3$ 的 102 个面挫折轨道各统计 65,536 个自旋态；同谱对的响应平方和为 32、64。[代码](scripts/verify_ising.py) |
| `quantum` | 通过系数矩阵各子集的部分迹计算张量期望 | 192 次核对外另有四组见证，包括四拷贝、距离 $(1,4,4)$ 时的 $Q/E=21/24=7/8$。[代码](scripts/verify_quantum.py) |

逐题查新记录也给出物理模型到形式化输入的推导。例如 Ising 模块从面集高温多项式出发，独立程序从自旋能量出发；Werner 奇数支在一般有序环中列出取等根的方程，文稿用实数正根满足它们。[输入与先例](records/research.md)

## 双语论文 / Papers

两份论文共用 TeX 导言和 BibTeX 文献表。已提交的 PDF 均为五页，使用 Tectonic `0.17.0+20260731`、环境变量 `SOURCE_DATE_EPOCH=1795824000` 和下列资源包的本地子集离线编译。首次运行下列命令时，Tectonic 可按需下载宏包与字体。Both typeset papers and their editable sources are included. [导言](paper/preamble.tex) · [文献](paper/references.bib) · [中文 PDF](paper/paper-zh.pdf) · [English PDF](paper/paper-en.pdf)

```sh
cd paper
tectonic -X compile --bundle https://data1b.fullyjustified.net/tlextras-2022.0r0.tar paper-en.tex
tectonic -X compile --bundle https://data1b.fullyjustified.net/tlextras-2022.0r0.tar paper-zh.tex
```
