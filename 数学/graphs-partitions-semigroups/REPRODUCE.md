# 图幂、等和分拆与数值半群的复现 / Reproducing the three results

从仓库根目录进入本专题。下文 Lean、Python 和论文三个命令块各自以本专题目录为起点。From the repository root, enter the study directory. Start each of the three command blocks below from this directory.

```sh
cd 数学/graphs-partitions-semigroups
```

The Lean project uses the Lean 4.11.0 standard distribution with no external packages. The numerical checks use Python 3.11 and its standard library. Place Lean's `elan` and Python on `PATH`.

## Lean 4

```sh
cd lean
lake build
lake env lean -DwarningAsError=true Audit.lean
```

`lean-toolchain` pins the compiler. `lakefile.toml` treats warnings as errors. `Audit.lean` prints theorem statements and transitive axiom dependencies. Only `propext`, `Classical.choice` and `Quot.sound` occur in those dependencies. The archived run used a fresh copy of the Lean source tree with all `.lake` directories and compiled objects excluded. [Complete transcript](records/lean-audit.txt)

| To build a single topic in `lean/` | What the entry points prove |
| --- | --- |
| `lake build Subcritical` | `NextGraph.graph_power_chromatic` gives an existence equivalence for every palette size. `NextGraph.graph_power_rigidity` classifies the fibers of every optimal coloring of the infinite graph defined by walks. |
| `lake build Band` | `ShiftedPartitions.shifted_band` constructs the profile at every admissible point. `ShiftedPartitions.all_rational_slopes` produces one beyond any prescribed bound on every reduced slope in the band. `Equitable` requires an actual partition of all labels. |
| `lake build TightThreshold` | `TruncatedSemigroup.apery_table_exact` and `pf_table_exact` separately characterize the two tables for every admissible family. `type_exact`, `all_indices_are_pseudo`, `enumeration_injective` and `type_regimes` enumerate and count the gaps at or above the second threshold. |

`lake build PackingAll` builds the companion coloring theorem with one special color. `lake build RectangularSemigroup` builds the full-rectangle formulas, including the case of two rows. In the semigroup declarations `last`, `stride`, `tail` and `dilation` denote $M,h,c,d$. `Family.bezout` expresses $\gcd(Mh+c,d)=1$ by an integer Bézout identity. `PseudoFrobenius` quantifies over every positive member of the semigroup.

## Independent numerical checks

Run each command from the study directory with Python assertions enabled. All three terminate locally and require no downloads.

```sh
python scripts/check_graph.py
python scripts/check_partitions.py
python scripts/check_semigroups.py
```

1. Breadth-first search constructs each radius ball using the four graph steps, finds the least admissible pair gap and residue modulus, and checks every possible midpoint in a tight triple. It scans all 29 integers $4\le p\le32$.
2. The partition check sums the actual largest unused labels for every prefix and counts the large labels individually. It checks two lattice points for each of the 20 reduced slopes in the interval with denominator at most 25.
3. Dijkstra's algorithm uses the generators as weights on residues modulo $A$. The shortest path from zero gives the actual Apéry element in each residue. The script tests each candidate $w-A$ by adding all four generators, then compares both entire sets with the proposed tables. Its main scan covers $3\le h\le19$, $2\le M<h$, $1\le c\le h$, $1\le d\le h+1$ and $\gcd(A,d)=1$. Extra scans cover full rectangles through $h=32$ and the higher-dilation range reported in the transcript. These scans overlap and their counts are reported separately.

The numerical transcript contains outputs and exit status for all three commands. The universal quantifiers and the necessity of both thresholds are proved in Lean. [Numerical transcript](records/numerical-check.txt)

## Manuscripts

Both editions use this study's bibliography and the shared mathematics preamble. [Bibliography](paper/references.bib) · [Preamble](../tex/preamble.tex)

The following commands select the Tectonic bundle used for the checked PDFs. A first run may fetch the bundle's fonts and packages.

```sh
cd paper
tectonic -X compile --bundle https://data1b.fullyjustified.net/tlextras-2022.0r0.tar paper-zh.tex
tectonic -X compile --bundle https://data1b.fullyjustified.net/tlextras-2022.0r0.tar paper-en.tex
```

The repository's PDFs used `SOURCE_DATE_EPOCH=1795824000`. The numbered statements and sources can also be checked directly in either TeX file. [Chinese manuscript](paper/paper-zh.pdf) · [English manuscript](paper/paper-en.pdf) · [Literature comparison](records/research.md)
