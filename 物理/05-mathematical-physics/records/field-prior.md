# 固定切口能否区分等谱周期链？ / Anchored separation of isospectral chains

## 物理量与可证结论

考虑单位跃迁的一维离散方程 $u_{j+1}+u_{j-1}+V_j u_j=E u_j$，其中 $V_j$ 取 $V_A,V_B$。记 $a=E-V_A$、$b=E-V_B$，单站矩阵为 $S(v)=\left(\begin{smallmatrix}v&-1\\1&0\end{smallmatrix}\right)$。固定切口并约定 $M_w=S(w_1)\cdots S(w_{12})$，最右字母先作用于输入 $(1,0)^T$。两词为 $L=011001101001$ 和 $R=011010011001$。交换边界读出分量、移动切口或改变相对朝向都需要重新计算响应。

对任意交换环上的两个 $2\times2$ 站点矩阵，两词单周期乘积的特征多项式相等。取 $S(a),S(b)$ 即得在各能量和 Floquet 乘子下相同的特征方程。具体地，$P=0110$ 与 $Q=1001$ 是两个矩阵块交换顺序得到的词，迹和行列式相等。将二阶 Cayley–Hamilton 迹恒等式应用于 $L=PPQ$ 和 $R=PQQ$，得到 `twin_trace` 与 `twin_floquet`。两词的二面轨道不同。

同一切口留下的信息由 `anchored_difference` 给出：

$$M_L-M_R=(a-b)\begin{pmatrix}-(a+b)&ab\\-ab&a+b\end{pmatrix}.$$

当 $a\ne b$ 时，若第一列为零，则 $a+b=ab=0$，与无零因子条件矛盾。故已知二选一时，各实能量处的一次固定输入、两个有符号输出分量就足以辨认层序。令 $t=(a+b)/2$、$h=(a-b)/2$，$D=h^2$。对固定的两个势，扫动能量允许 $t$ 取遍实数。响应差的欧氏范数平方为

$$G(t,h)=(2h)^2\big[4t^2+(t^2-D)^2\big].$$

若 $D\le2$，扣除 $(2h)^2D^2$ 后余项为 $(2h)^2t^2[t^2+2(2-D)]$。若 $D\ge2$，扣除 $(2h)^2(4D-4)$ 后余项为 $(2h)^2(t^2-D+2)^2$。因此所得为真实最小值。在 $h\ne0$ 时，弱对比取等恰为 $t=0$，强对比取等恰为 $t^2=D-2$。在阈值 $D=2$ 处两个描述一致。Lean 在有序交换环上证明不等式与等号条件，并在非负数存在平方根的假设下证明强对比的达到性。$h=0$ 时响应差恒为零。

对固定探针 $S(3),S(4)$，可单独比较所有等长二元词的迹。短于12时，迹相同蕴含两个词属于同一旋转、反转轨道。在长度12，两个不同轨道撞迹只能是上面的 $L,R$。因此该特定探针已经分出12位的224个轨道中的222个单例，余下两个轨道同属一类。词的两个字母有标签，对换 $A,B$ 没有另外取商。本记录的单探针分类覆盖到长度 12。

## 已有文献与优先权

- Lawton、Louder、McReynolds 在 §4.3 第181页明确给出正词 `aababbaabbab` 和 `aababbabaabb`，并记载12是去除循环与反转等价后的首个长度。取 `a=0,b=1` 后它们恰为本文两个二面轨道的字典序代表。词对本身与最短性已有明确先例。[原文 DOI](https://doi.org/10.4171/GGD/393) · [出版社 PDF](https://ems.press/content/serial-article-files/29814)
- Bochi 与 Laskawiec 的 §3.3、式 (3.10) 给出二阶等谱词的具体替换构造，并援引前述最短性。该文处理两个任意二阶矩阵。[论文，arXiv:2301.12574](https://arxiv.org/abs/2301.12574)
- 在 Jacobi 算子逆谱理论中，用 Dirichlet 型数据细分等谱族已有系统研究。Gesztesy、Krishna 与 Teschl 的工作给出了相应的逆谱刻画。[作者文章页](https://www.mat.univie.ac.at/~gerald/ftp/articles/IsoJac.html)

截至 2026-11-28，已用上述文献的正词、二进制代表和 `binary periodic discrete Schrödinger isospectral words`, `fixed boundary monodromy`, `anchored transfer matrix`, `sharp gap`, `Dirichlet data`, `period 12` 等组合检索，另检查两篇给出相同词对的原文。未定位同一对具体切口的矩阵差、全能量锐间隔以及 $S(3),S(4)$ 一次探针分类的直接出处。这些命题可能是既有恒等式的特例或未单独发表的算例，全球首创性尚待确认。

## 独立核对 / Independent checks

The script propagates the scalar site recurrence with exact integers or fractions. It compares the trace with determinants of the full 12-site periodic and antiperiodic Hamiltonians, obtained by fraction-free elimination. It groups all 8,191 binary strings of lengths 0 through 12 by probe value and computes dihedral representatives independently of the Lean hints. It checks both sharp-gap regimes, including rational extremizers $h=1,t=0$ and $h=3/2,t=\pm1/2$. [Python source](../scripts/verify_field.py) · [Lean source](../lean/Frontiers/FieldTheory.lean)
