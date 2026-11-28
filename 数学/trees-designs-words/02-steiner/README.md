# 一个不可排序的 27 阶 Steiner 三元系

在循环群 $V=\mathbb Z/27\mathbb Z$ 中，把下列五个三点集的所有平移作为块。

$$
\{0,9,18\},\quad\{0,1,3\},\quad\{0,4,11\},\quad\{0,5,15\},\quad\{0,6,14\}.
$$

**定理。** 这些块构成 Steiner 三元系。任意删去三个不同的点，剩余 24 点都能分成八个块。因此，每个点的线性排序都有一个能被块分拆的非空真连续段；最后 24 个位置就给出这样的连续段。

Kreher 与 Stinson 在 2019 年论文第 68 页询问，能否在 $n\equiv3\pmod6$ 的阶数上构造不可排序的完整 Steiner 三元系。这里给出 $n=27$ 的一个实例。该阶的循环三元系早已分类，本结果核验的是其删三点匹配与不可排序性质。[原问题及定义](https://bica.the-ica.org/Volumes/86/Reprints/BICA2019-07-Main-Reprint.pdf) · [27 阶传递三元系的分类](https://doi.org/10.1090/S0025-5718-1992-1106962-5)

## 证明

**一、每对不同点恰好落在一个块内。** 两点的无向循环距离取 $1$ 至 $13$。四个长轨道的基块分别给出距离集 $\{1,2,3\}$、$\{4,7,11\}$、$\{5,10,12\}$、$\{6,8,13\}$。每个距离只出现一次。当一个这样的点对在群上平移时，它扫过该距离的全部 27 个点对各一次。余下距离 $9$ 的点对恰由短轨道 $\{u,u+9,u+18\}$ 提供，这些块是子群 $\{0,9,18\}$ 的九个陪集。因此共有 $4\cdot27+9=117$ 个不同的块，覆盖全部 $\binom{27}{2}=351$ 个点对。

**二、删三点后有精确覆盖。** 通过平移，可把三个删除点写成 $\{0,a,b\}$，其中 $1\le a<b\le26$。对这 $\binom{26}{2}=325$ 种输入，附带证书逐一给出八个块。例如删去 $\{0,1,2\}$ 时，可取

$$
\begin{gathered}
\{4,5,7\},\ \{6,15,24\},\ \{3,10,26\},\ \{9,13,20\},\\
\{18,19,21\},\ \{8,14,22\},\ \{11,17,25\},\ \{12,16,23\}.
\end{gathered}
$$

证书用五个基块及平移量指定每个块。检查从三个删除点已占用开始，每读入一块便检查它与已占用点不相交，然后加入其三个点。读完八块时，已占用点必须恰为 $V$。Lean 对这一检查器按块数归纳证明，任何通过的证书都使删除点出现零次，其余点各出现一次，随后用内核逐行归约。由于每个块的任意平移都是块，这一结论覆盖全部 $\binom{27}{3}=2925$ 种删除。Python 独立使用普通集合的包含与差运算，再次核对了全部 2925 种。[证书表](SteinerData.lean) · [形式证明](Steiner27.lean)

**三、任意排序都有可分拆的真连续段。** 设排序为 $x_0,x_1,\ldots,x_{26}$。删去 $x_0,x_1,x_2$，第二步给出的八个块刚好分拆 $x_3,\ldots,x_{26}$ 的点集。这是长为 24 的非空真后缀，符合原文定义中对所有非空真连续段的要求。[定义，第 64 页](https://bica.the-ica.org/Volumes/86/Reprints/BICA2019-07-Main-Reprint.pdf)

## 复现与形式化入口

在本目录内运行。Lean 工具链固定为 `leanprover/lean4:v4.11.0`，证明只依赖 Lean 自带的库。Python 3 只使用标准库。

```sh
lake build
python search.py
```

`Steiner27.design_is_steiner` 证明每个块有三个不同点，且包含任意给定点对的块按点集唯一。`Steiner27.every_three_point_deletion` 给出八块覆盖，并逐点指定重数。`Steiner27.every_ordering_has_partitioned_suffix` 量化全部双射排序。`Steiner27.nonsequenceable_STS27` 同时断言设计公理成立且该系统不可排序。Lean 代码中的块由“基块编号、平移量”表示，短轨道允许同一块有多个表示，唯一性指它们的点集相等。`#print axioms` 对最终定理列出 `propext`、`Classical.choice` 和 `Quot.sound`。

`search.py` 按无向距离枚举循环设计，并用精确覆盖回溯寻找匹配。三点集在平移下分为 109 个轨道。其中 108 个长轨道各有 27 个元素，短轨道 $\{u,u+9,u+18\}$ 有 9 个元素。将代表的覆盖平移到含零的三点集，得到 325 行证书。`python search.py --lean-data` 可将这两张 Lean 数据表重新输出到标准输出。独立检查的实测摘要如下。

```text
117 blocks; 109 translation orbits of all three-point deletions covered
325 rooted certificates, 8 blocks in each
2925 unordered three-point deletions rechecked directly
```

## 文献范围

- Kreher 与 Stinson 给出 $n\equiv1\pmod6$、$n\ge13$ 时的不可排序构造；论文末节明确提出 $3\pmod6$ 的构造问题。本例回答其中的存在性问句，阶数为 27。[2019 年原文，定理 3.1 与第 68 页](https://bica.the-ica.org/Volumes/86/Reprints/BICA2019-07-Main-Reprint.pdf)
- Colbourn、Magliveras 与 Mathon 分类了全部 71 个 27 阶点传递三元系，记录其中有八个循环型。该论文统计了覆盖全体点的平行类。这里要求对**每个**预先指定的三点集都能覆盖其补集，包含了 2808 个非块三点集。[1992 年原文，第 2 节](https://doi.org/10.1090/S0025-5718-1992-1106962-5)
- Kwan 的主定理给出几乎所有适当阶数的 Steiner 三元系在全体点上有完美匹配。Bryant、Davies 与 Neubecker 的文章研究删任意**一个**点后可完美匹配的部分三元系。至 2026 年 11 月 28 日，对上述论文及随后可检索研究的核对中，尚未定位此前明述本阶数删三点结论或该例不可排序性的结果；这一检索有覆盖范围限制。[Kwan](https://arxiv.org/abs/1611.02246) · [Bryant、Davies 与 Neubecker，2026 年在线](https://doi.org/10.1002/jcd.70038)
