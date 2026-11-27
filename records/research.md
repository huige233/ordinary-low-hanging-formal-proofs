# 文献与研究边界 · Prior work

## 四点动力学

四点上用带平移量的指数作最佳一致逼近已有交错定理。仓库在等间隔、正双通道特例中写出了显式残差，并验证最近的单指数具有物理允许的背景和振幅。[Cabello Sánchez、Fernández Torvisco 与 Arias，2021，引理 2](https://doi.org/10.3390/math9080862)

指数回归的模型区分与稳健实验设计也有长期研究。这里求解的是带未知背景、四次等间隔读数、逐点有界误差以及指定速率和组分范围下的确定性最坏间隔。验证的具体内容包括九次方程、连续参数不等式与两个无法区分的边界模型。[Biedermann、Dette 与 Pepelyshev，2007](https://doi.org/10.1016/j.jspi.2006.03.015) · [Dette 与 Titoff，2009](https://doi.org/10.1214/08-AOS635)

## 抗故障光谱

多组分吸收光谱以标定的消光系数拟合浓度，背景干扰下的波长选择有既有实践。标定实例采用 Scott Prahl 整理的水溶液数据，十三行全部可与原表逐项核对。读数示例是人为加入已知误差的一组数据，设计保证成立于固定表值与模型假设下。[IUPAC 建议](https://doi.org/10.1351/pac198860091449) · [背景校正与波长选择](https://pubmed.ncbi.nlm.nih.gov/9864449/) · [OMLC 标定来源](https://omlc.org/spectra/hemoglobin/summary.html)

可行输出集合的中点与不可区分样品对属于最优恢复理论。有界测量误差下的传感器选择和任意坏通道的可辨识性条件亦已有先例。这里给出两套指定响应的完整精确通道数–误差关系，及能达到边界的样品方向。[Micchelli 与 Rivlin，1977](https://link.springer.com/book/10.1007/978-1-4684-2388-4) · [Wang、Sznaier 与 Dabbene，2013](https://robustsystems.coe.neu.edu/sites/robustsystems.coe.neu.edu/files/systems/papers/Yin_CDC13.pdf) · [Fawzi、Tabuada 与 Diggavi，2014](https://doi.org/10.1109/TAC.2014.2303233)

## 连续反应的淬灭排程

连续一级反应的中间体曲线及已知速率下的最佳停止时间是反应工程基础。要求每个点分别受到多份保护，也与容错设施选址的覆盖条件有联系。这里用速率的对数坐标得到预定淬灭时间的精确最坏收率和样品数下界，允许每份独立偏时以及任意至多 $f$ 份丢失。[密歇根大学反应工程讲义，第 22–25 页](https://websites.umich.edu/~elements/7e/powerpoints/2022lectures/Lecture%2012-Multiple%20reactions.pdf#page=22) · [Khuller、Pless 与 Sussmann，2000](https://doi.org/10.1016/S0304-3975(98)00222-9)

The repository treats the three questions as model-specific conjectures with reproducible solutions. The sources identify established ingredients and related work. Historical priority of these specializations, empirical performance and publication status are open to independent assessment.
