# Four inverse and extremal problems in mathematical physics

[中文](README.md) · [English paper](paper/paper-en.pdf) · [中文论文](paper/paper-zh.pdf) · [Reproduction guide](REPRODUCE.md) · [Prior-art review](records/research.md)

Can one boundary input distinguish two periodic stacks with identical Floquet spectra? Do partition functions at every pair of couplings determine which plaquettes of a spin glass are frustrated? The two inverse problems have different answers. Two further studies give sharp results for digital dephasing control and a six-cell Werner witness. Each study has its own Lean module, independent calculation and literature record.

| Study | Theorem | Evidence |
| --- | --- | --- |
| Multiphase dephasing control | For every $q\ge1$ the positive lengths are $4qb$ for $b\ge2$, plus $4q$ for even $q$. At eight rounds exactly two schedules minimize switches, with five each. Three phases and 24 ticks admit 56 schedules. | [Lean](lean/Frontiers/PulseComb.lean) · [Prior art](records/pulse-prior.md) |
| Periodic Schrödinger stacks | One trace probe leaves only the known pair ambiguous among 224 rotation/reversal orbits at length 12. For distinct potentials and the specified cuts, one boundary input with two readouts separates that pair at every real energy. The optimum squared separation and all minimizing energies are explicit. | [Lean](lean/Frontiers/FieldTheory.lean) · [Prior art](records/field-prior.md) |
| Planar ±J Ising frustration | The bivariate polynomial separates all frustration orbits on the $2\times2,3\times2,4\times2$ rectangles. Three coefficient probes leave one ambiguity among 102 orbits on the $3\times3$ square. Those two full polynomials agree, while the sums of squared single-edge responses are 32 and 64. Dimensions count faces. | [Lean](lean/Frontiers/StatMech.lean) · [Prior art](records/ising-prior.md) |
| Werner endpoint on a six-cycle | At any copy number, let $s$ be the sum of the pairwise Hamming distances of the three matched codewords. Within this six-cell support, over states of Schmidt rank at most two with positive weighted cross-edge energy, the minimum expectation divided by that energy is $1$ for even $s$ and $1-2^{-s/3}$ for odd $s$. A one-copy qutrit attains the universal minimum $1/2$. | [Lean](lean/Frontiers/Quantum.lean) · [Prior art](records/quantum-prior.md) |

## Two examples

The optimal three-phase schedule switches after ticks 3, 9, 12, 15 and 21. The signs on each phase read `+--+-++-`. Their zeroth, first and second moments vanish, cancelling the independent offsets and linear drifts and the common quadratic drift. [Phase model and arbitrary-phase optimality](lean/Frontiers/PulseComb.lean)

For the words `011001101001` and `011010011001`, take half-contrast $h=1$ and set the energy to the midpoint. The Floquet polynomials agree. At boundary input $(1,0)$ the outputs differ by $(0,2)$, giving a squared distance of 4, the smallest possible at this contrast. [Matrix difference and sharp bound](lean/Frontiers/FieldTheory.lean)

## Verification

All four modules built independently with Lean 4.28.0 and its bundled libraries. The transitive axiom audit passed for 68 public theorems, with 13, 13, 17 and 25 in table order. Four independent Python checks use polynomial division, spin-energy multiplicities and direct matrix computations. [Lean transcript](records/lean-audit.txt) · [Calculation output](records/numerical-check.txt) · [Commands](REPRODUCE.md)

```sh
cd lean
lake build
lake env lean -DwarningAsError=true Audit.lean
```

Single-phase spectral-null codes, the trace-equivalent pair, Ising gauge symmetry and the cyclic Choi inequality have documented precedents. Priority of the refinements remains unconfirmed. AI carried out the derivations, formalization, writing and computation in response to the user's research brief. The work has not been peer reviewed. [Prior art and research questions](records/research.md) · [LaTeX sources and bibliography](paper)
