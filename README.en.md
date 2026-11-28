# 一般低垂的形式化证明

[中文](README.md) · [Physics](物理/README.en.md) · [Chemistry](化学/README.en.md) · [Physics manuscript](物理/paper/paper-en.pdf) · [物理中文论文](物理/paper/paper-zh.pdf)

Topics 1, 2 and 4 address the four-colour reconstruction of caterpillars, a nonsequenceable Steiner triple system, and the avoidability index of a formula with reversal. Each topic links its mathematical proof, Lean statements and reproducible computations in [物理](物理/README.en.md).

The mathematical physics section covers multiphase clocks, periodic Schrödinger stacks, Ising frustration and Werner supports. It includes Lean proofs and independent computations for the four studies and three follow-ups. [Seven studies](物理/05-mathematical-physics/README.en.md) · [Prior-art review in Chinese](物理/05-mathematical-physics/records/priority-zh.md)

The chemistry section covers optimal timing for four decay measurements, concentration recovery with one faulty wavelength, and quench schedules that tolerate sample loss. Each result has its own verification command. [Chemistry paper](化学/paper/paper-en.pdf) · [Reproduction](化学/REPRODUCE.md) · [Opus 5.5 review and verification logs](化学/review/README.md)

## Earlier results

### Rigidity of graph powers, equal-sum partitions and numerical semigroup type

[中文](README.md) · [English paper](paper/paper-en.pdf) · [中文论文](paper/paper-zh.pdf) · [Reproduction](REPRODUCE.md)

Three theorems on infinite families have separate mathematical proofs, Lean 4 developments, computations and comparisons with prior work.

| Problem | Theorem | Formalization |
| --- | --- | --- |
| Powers of integer distance graphs | For $p\ge4$, the $(2p-4)$th power of $D(1,2p)$ has chromatic number $W=p(2p-5)+1$. Two vertices in any optimal coloring have the same color exactly when they are congruent modulo $W$. | [Chromatic number and rigidity](lean/Subcritical.lean) |
| Equal-sum partitions with prescribed sizes | For $k\ge1000$, $29/10\le(n+1)/k\le3$ and integral target $S=n(n+1)/(2k)$, an explicit profile passes all prefix inequalities and admits no equal-sum partition. Every rational slope in this interval gives arbitrarily large examples on $n=ak-1$. | [Construction and unboundedness](lean/Band.lean) |
| Four-generated numerical semigroups | Two sharp dilation thresholds characterize when the proposed Apéry table and the proposed pseudo-Frobenius table are valid. At and above the second threshold, fixing the number of preceding full rows leaves three possible types, distinguished by the length of the last row. | [Sharp thresholds](lean/TightThreshold.lean) · [Membership, boundary and type](lean/TruncatedSemigroup.lean) |

### How rigidity follows from three points

The allowed steps on the integer line are $\pm1$ and $\pm2p$. Distinct vertices reachable from each other in at most $2p-4$ steps must have different colors. Any three vertices of one color span at least $2W$. At equality their middle vertex is the midpoint. In an optimal coloring each window of $2W$ consecutive vertices contains two copies of every color. Moving the window by one vertex forces least positive period $W$. The first values are **13, 26 and 43** at $p=4,5,6$. [Independent graph search](scripts/check_graph.py)

A companion formalization allows one color of separation radius one and gives all other colors radius $s$. For positive $p,s$ with $s\ge2p-3$, set $L=2p(s+1-p)+p$. Exactly $1+\lceil(p+1)L/(2p+1)\rceil$ colors suffice. Higher parameter ranges overlap with prior circulant independence results. [Companion theorem](lean/PackingAll.lean) · [Source comparison](records/research.md)

### A prefix-feasible profile with a one-label shortage

Arrange the blocks in increasing order of size. If the first $j$ blocks contain $T$ places, the $T$ greatest labels must sum to at least $jS$. Our profile uses sizes **2, 3, 6 and 7**, with exactly six triples. At $(n,k,S)=(3160,1090,4582)$, the multiplicities are $867,6,111,106$. The least slack on any nonempty proper prefix is 1737. Nevertheless, the pairs and triples need at least 1740 labels of size at least $S-n$, and only 1739 exist. [Direct prefix computation](scripts/check_partitions.py)

### Separate thresholds for the two semigroup tables

Let $2\le M<h$, $1\le c\le h$, $A=Mh+c$, and choose any positive $d$ coprime to $A$. The semigroup is $H=\langle A,A+d,A+hd,A+(h+1)d\rangle$. Write each $0\le r<A$ as $r=ih+j$, with $0\le j<h$. The proposed least element of $H$ in residue $dr\bmod A$ is $w=\max(i,j)A+dr$. This holds in all cells exactly when $d\ge D_A=\min(h-c,\max(0,h-M-2))$. The four boundary segments in the manuscript give precisely the pseudo-Frobenius numbers $w-A$ exactly when $d\ge D_P=\min(h-c,h-M-1)$. In this range the type is $2M-1$, $2M$ or $2M+1$ according as $c<M$, $c=M$ or $c>M$.

At $M=2,h=6,c=1$ the thresholds are 2 and 3. For $d=1$ the proposed gap $57=3\cdot19$ belongs to $H$. At $d=2$ the Apéry formula holds, but adding the generator 25 to the proposed pseudo-Frobenius number 37 gives the gap 62. At $d=3$ both formulas hold. [Numerical verification](scripts/check_semigroups.py) · [Full rectangles, conductor and type](lean/RectangularSemigroup.lean)

### Verification

- Pinned Lean 4.11.0, source-only build, theorem types and transitive axiom dependencies. [Lean transcript](records/lean-audit.txt)
- Independent Python computations from the graph steps, the labels and the semigroup generators. [Numerical transcript](records/numerical-check.txt)
- The two manuscript editions give full proofs. The literature notes identify overlapping subfamilies and the precise scope of each comparison. The AI-assisted manuscript awaits independent peer review and priority assessment. [Literature notes](records/research.md) · [Manuscript sources](paper)
