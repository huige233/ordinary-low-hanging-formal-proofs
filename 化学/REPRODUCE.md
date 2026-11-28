# 复现与证书范围 · Reproduction

需要 Python 3.10 或更新版本、`z3-solver==4.15.4.0` 和 Lean 4.28.0。Lean 仅使用自带的 `Std`。从仓库根目录进入 `化学/` 后运行本页命令。使用 elan 时，验证脚本会在固定了工具链的 `lean/` 中启动 Lean。首次安装工具链和 Python 包需要联网。[Lean 安装](https://lean-lang.org/install/)

```sh
cd 化学
python -m pip install -r requirements.txt
python scripts/verify.py all
```

统一命令逐题运行证明源码和求解器。也可单独运行一项，或在一项后添加 `--lean /path/to/lean` 指定可执行文件。

| 单独运行 | 核验范围与预期结果 |
| --- | --- |
| `python scripts/verify.py kinetics` | 四点最佳残差，任意允许的快率，连续参数盒与所有竞争间隔，代数实根及噪声临界。32 个 `UNSAT`、2 个 `SAT`，两次精确根隔离。[记录](kinetics/records/verify.txt) |
| `python scripts/verify.py spectroscopy` | 共同观测的充要条件及误差引理由 Lean 检查。两种响应各遍历 5,812 个通道集。洛伦兹谱检查 7,799 个有界共同子集及一个无界见证。公开标定检查 7,800 个有界子集并运行浓度估计示例。[合成谱记录](spectroscopy/record.txt) · [标定谱记录](calibration/record.txt) |
| `python scripts/verify.py calibration --check-source` | 可只重算公开标定案例。该选项还从 OMLC 取回原表，对照已保存的全部 26 个系数。离线复现时可省略 `--check-source`。[表格](calibration/prahl-540-588.txt) · [反演实例](calibration/example.txt) |
| `python scripts/verify.py process` | Lean 审计任意样品数的计数、覆盖和收率引理。Z3 作 17 项查询，另以精确分数验证 22% 方案的两个指数端点和速率区间覆盖。[Z3 等记录](process/verification.txt) · [Lean 记录](process/lean-audit.txt) |

`UNSAT` 表示所列反例条件无解。`SAT` 表示所列边界或具体样品分配可行。Z3 与有理数运算分别运行，记录可被重新生成。标准库的公理依赖由每个 Lean 文件末尾的 `#print axioms` 输出。脚本会核对工具版本，子过程遇错即终止。全部证明默认离线。

## 单独使用计算器

```sh
python kinetics/design.py design 0.1 1000
python kinetics/design.py readings 0.015 2 1 0.68 0.52
python calibration/estimate.py --example
python process/design.py --samples 7 --failures 1 --rates 1 8 --timing 0.8 1.2
```

The kinetics tool reports the equal-spacing schedule or checks an observed error box for compatibility with a physical single exponential. The concentration estimator accepts `nm=absorbance` values and returns the extrema under one possible bad channel. The process planner accepts an aliquot budget, a failure budget, rate bounds and multiplicative clock bounds. Times use the reciprocal of the rate unit. The planners print decimal approximations. The certificates use rational or algebraic arithmetic for the reported bounds. [完整运行输出](records/verification.txt)

## 研究稿

`paper/` 中有独立的中英文 PDF 及 LaTeX 源文件。使用 XeLaTeX 或 Tectonic 编译，中文稿需要 `xeCJK` 和 Fandol 宋体或 `gbsn00lp.ttf`。例如在已安装相应包与字体的 TeX Live 环境中运行以下命令。

```sh
cd paper
xelatex paper-zh.tex
xelatex paper-en.tex
```

The compiled PDFs are included so that the TeX toolchain is optional for proof replay. The finite tables, assumptions and proof boundaries are also available as Markdown in the topic directories.
