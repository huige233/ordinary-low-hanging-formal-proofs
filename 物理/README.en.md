# Physics

[中文](README.md)

## Inverse and extremal problems in mathematical physics

The four studies cover multiphase clocks, periodic Schrödinger stacks, Ising frustration and Werner supports. Three follow-ups give switch bounds under shared cubic drift, one-ended reconstruction of Ising strips of unknown width, and sharp bounds on seven-cell Werner supports. All seven use Lean 4.28.0. [Proofs, papers and reproduction](05-mathematical-physics/README.en.md) · [Prior-art review in Chinese](05-mathematical-physics/records/priority-zh.md)

## Discrete mathematics · Topics 1, 2 and 4

[English manuscript](paper/paper-en.pdf) · [Chinese manuscript](paper/paper-zh.pdf) · [Reproduction instructions](REPRODUCE.md)

| Topic | Lean-verified result | Sources and transcript |
| --- | --- | --- |
| **1. Four-color reconstruction of caterpillars** | The polynomial distinguishes four-spine caterpillars with at least five leaves at every spine vertex, without an upper bound on order. Through 100 vertices all admissible leaf counts are covered. | [Sources](01-caterpillars) · [Transcript](records/caterpillars.txt) |
| **2. A nonsequenceable Steiner triple system of order 27** | A cyclic system with 117 blocks admits a perfect matching after deletion of any three points. In every ordering, the final 24 points therefore form a proper interval partitioned into eight blocks. | [Construction and certificates](02-steiner) · [Transcript](records/steiner.txt) |
| **4. The avoidability index of the reversal formula $\psi_4$** | The exact index is **5**, with an explicit infinite avoiding word. Over four letters, an avoiding word of length 29 exists and every word of length 30 contains the formula. | [Proofs and certificate](04-reversal) · [Transcript](records/reversal.txt) |

For topic 1, attach $x,y,z,w$ leaves along a four-vertex spine, with $x,w\ge1$. Write $P(q)$ for the ordinary four-color principal specialization, using colors $0,1,2,3$. When all four entries of both tuples are at least five, the Lean kernel proves that equality of $P(q)$ implies equality up to reversal. At each order from 6 through 100, $P(2)$ separates all reversal classes, a total of **1,806,728** classes. The value $P(1)$ separates the orders. [Five-leaf theorem](01-caterpillars/Five.lean) · [Finite theorem](01-caterpillars/Census.lean)

The five coefficients in degrees 7 through 11 suffice when both tuples have entries at least eight and either both have $x+w<y+z$ or both have $x+w>y+z$. For any fixed $t\ge0$, the two evaluations $P(1),P(2)$ suffice throughout the family $(x,t,t,w)$. [Five coefficients](01-caterpillars/Reconstruction.lean) · [Two evaluations](01-caterpillars/Thin.lean)

The manuscript proves reconstruction from the full $P(q)$ whenever every spine vertex of both trees has at least four attached leaves. All four parameters can vary independently without upper bounds. The proof uses a primitive cube root of unity, the variance of the coloring weight and a boundary analysis. Section 1 specifies which arguments have been formalized. Unrestricted four-spine reconstruction remains open here. Topic 2 addresses the existence question at an order congruent to 3 modulo 6. Topic 4 characterizes Ochem's morphism on every ternary input: its image avoids the formula exactly when the input is square-free. [Four-leaf proof](01-caterpillars/min-four.md) · [Caterpillar conjecture](https://arxiv.org/html/2610.31785v1#S6) · [Triple-system question](https://bica.the-ica.org/Volumes/86/Reprints/BICA2019-07-Main-Reprint.pdf#page=6) · [Ochem's morphism](https://doi.org/10.1016/j.tcs.2021.10.013)

All three projects use Lean 4.11.0. The order-100 census and the length-30 upper bound use `native_decide`. The per-topic transcripts give the dependencies of the individual theorems. The bilingual manuscripts have not undergone journal peer review. [Reproduce the results](REPRODUCE.md)
