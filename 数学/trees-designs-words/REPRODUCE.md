# 逐题复现 / Reproducing each result

需要 Git、Python 3.10 或以上版本，以及能调用 `lake` 的 Lean 环境。三个子目录均用 `lean-toolchain` 固定 Lean 4.11.0。第 1 题的 `lake-manifest.json` 固定 mathlib 及其依赖；第 2、4 题只用 Lean 自带的库。

从仓库根目录进入本组。后续各代码块都从这里开始。From the repository root, enter this directory before running the commands below.

```sh
cd 数学/trees-designs-words
```

Use Python 3.10+ and Lean's `elan` on `PATH`. Only topic 1 uses mathlib. On the first checkout, the following optional step downloads the compiled mathlib cache and shortens that build.

```sh
cd 01-caterpillars
lake exe cache get Mathlib/Tactic.lean Mathlib/Algebra/Polynomial/Coeff.lean Mathlib/Algebra/Polynomial/Eval.lean Mathlib/Algebra/Polynomial/Derivative.lean Mathlib/RingTheory/Polynomial/Cyclotomic/Roots.lean Mathlib/Algebra/BigOperators/NatAntidiagonal.lean Mathlib/Data/Rat/Cast/Order.lean
cd ..
```

每次调用会构建所选项目、读取主定理的类型及其传递公理依赖，然后运行一个独立的 Python 计算。`--record` 保存该次运行的完整核验输出。Each call builds the selected project, prints statements and axiom dependencies, and reruns its independent check. Omit `--record` to leave the saved transcripts untouched.

```sh
python verify.py --topic 1 --record
python verify.py --topic 2 --record
python verify.py --topic 4 --record
```

| 课题 | Lean 验证的对象 | Python 复算 | 实测记录 |
| --- | --- | --- | --- |
| 1 | 五叶无界重构、五个系数的反演、固定相等内叶数族、至 100 顶点的重构 | `census.py` 用精确整数在每阶枚举反转代表，`derive.py --boundary` 独立展开四叶边界公式 | [Lean 与枚举](records/caterpillars.txt) · [手稿恒等式](records/caterpillar-identities.txt) |
| 2 | 三元系公理、任意删三点后的八块匹配、任意排序都有坏后缀 | `search.py` 用集合检查全部 2,925 种删除 | [steiner.txt](records/steiner.txt) |
| 4 | 五字母无限避免词、四字母 29/30 临界长度、所有字母表大小的判定 | `lower_certificate.py` 重生成搜索树并逐字比对证书 | [reversal.txt](records/reversal.txt) |

The two large finite computations (the order-100 census and the four-letter upper bound of 30) use Lean's `native_decide`. Their transitive axiom lists include `Lean.ofReduceBool`. The other audited theorems identify their dependencies individually in the transcripts. The manuscript also develops a wider unbounded caterpillar result on paper. Its status is stated in Section 1.

第 1 题另用 SymPy 核对手稿的边界分类。在 `01-caterpillars/` 安装 `sympy` 后，运行 `python derive.py --boundary`，会逐项核对方差与九至十一次系数的恒等式、三个有限候选对和整个五叶例外族的模 11 余数。运行 `python derive.py` 可查看正色脊点着色对六至十一次系数的完整符号展开。The standard per-topic Python checks use only the standard library. The separate manuscript check requires SymPy.

## 中文和英文论文

从本组目录进入 `paper/` 编译两种语言的手稿。Tectonic 首次运行可能下载字体和宏包。两份手稿使用同一份[数学分区排版前言](../tex/preamble.tex)。

```sh
cd paper
tectonic -X compile --bundle https://data1b.fullyjustified.net/tlextras-2022.0r0.tar paper-zh.tex
tectonic -X compile --bundle https://data1b.fullyjustified.net/tlextras-2022.0r0.tar paper-en.tex
```

[中文 PDF](paper/paper-zh.pdf) · [English PDF](paper/paper-en.pdf) · [TeX sources](paper)
