# 八个波长能否保留十三个波长的抗故障精度？

在一厘米光程下估计氧合血红蛋白浓度，同时拟合脱氧血红蛋白和未知的线性基线。候选为 540 到 588 nm 的十三个波长，步长 4 nm。允许一个读数任意失真，其余每个读数的吸光度误差至多为 $\varepsilon$。在这些条件下，**八个是保留全配置最坏误差所需的最少波长数**。

一组最优选择是 **540、544、548、564、576、580、584、588 nm**。共有 18 组最优八波长设计。最优七波长设计唯一，为 552、556、564、576、580、584、588 nm。

| 波长数 | 最优误差系数（µM / 吸光度单位） | $\varepsilon=0.001$ 时（µM） |
| --- | ---: | ---: |
| 7 | 33280000000/143657073 | 0.23166 |
| 8 | 121540000000/541841617 | 0.22431 |
| 13 | 121540000000/541841617 | 0.22431 |

## 数据与模型

`prahl-540-588.txt` 保留 OMLC 的十进制原值，单位为 $\mathrm{M}^{-1}\,\mathrm{cm}^{-1}$。计算将其当作精确的标定输入，将两个浓度用 µM 表示。波长 $w$ 的预测吸光度是 $10^{-6}(e_{O,w}c_O+e_{D,w}c_D)+b_0+b_1w$，其中 $c_O,c_D\ge 0$。结论取决于所选标定表、光程、单一失效假设和仿射基线。仪器带宽、不同介质的散射、系数自身的不确定度或光程误差，均需另行建模。该数据表由 Scott Prahl 整理，基础数据来自 W. B. Gratzer 和 N. Kollias。[原始水溶液消光系数表](https://omlc.org/spectra/hemoglobin/summary.html)

## 精确证书

浓度单位沿用 OMLC 按 64,500 g/mol 整分子血红蛋白所作的摩尔换算。以血红素当量报告的摩尔浓度须先统一口径。

两组相容参数各可删去一个不同的坏点。两组在其余共同好波长上的预测之差至多为 $2\varepsilon$。对每个共同集合，程序构造对数据行的有理线性组合，恰好提取氧合浓度坐标。其系数的一范数给出上界。另一个有理参数方向恰好达到该界。把两个浓度共同平移到非负象限即可得到物理可行的一对样品。两组共享好点上的读数取中点，两个可能失效的位置各取另一组相容的读数。因此任何估计器都承担相应的最坏误差。全部可行浓度的最低、最高值的中点达到这个界。一般论证见[光谱课题](../spectroscopy/README.md)。

`verify.py` 重建 7,800 个共同好集合的成对有理数证书，然后比较 6 至 13 个波长的全部 5,812 种选择。低于 6 个波长也无法恢复全精度，因为添加一个读数总可以选择忽略。Z3 独立复核表中三个代表性设计，逐一排除超过界值的可行方向，并找到等号见证。[运行记录](record.txt)

## 使用

```text
python verify.py
python verify.py --check-source
python estimate.py --example
python estimate.py --epsilon 0.001 540=0.412556 544=0.418604 548=0.399188 564=0.332294 576=0.408176 580=0.673180 584=0.2881964 588=0.2054416
```

默认核验离线。`--check-source` 另行访问 OMLC，并逐项比对 26 个消光系数。最后一行是合成读数，其中 580 nm 带有 0.300 吸光度单位的偏差，预设的氧合、脱氧浓度分别为 5 和 3 µM。按给定读数得到的氧合浓度区间约为 $[4.8620275,5.0000000]$ µM。区间包含预设值，半径约 0.0689863 µM。0.22431 µM 是在看见读数之前对最坏情况的保证。[实例输出](example.txt)

## English summary

For a two-component Beer–Lambert mixture with an unknown affine baseline, one arbitrarily corrupted wavelength and bounded absorbance errors on the other readings, the eight wavelengths listed above attain the same sharp oxyhemoglobin uncertainty as all thirteen. The extinction coefficients come from the OMLC water-solution table. The observation example is synthetic. The estimator returns the midpoint and radius of the hull of all feasible nonnegative concentrations. The local verifier rebuilds all finite-design certificates with rational arithmetic.
