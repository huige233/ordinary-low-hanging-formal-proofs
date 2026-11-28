# Four inverse and extremal problems in mathematical physics

[中文](README.md) · [English paper](paper/paper-en.pdf) · [中文论文](paper/paper-zh.pdf) · [Reproduction guide](REPRODUCE.md) · [Priority review of all seven studies (Chinese)](records/priority-zh.md)

Can one boundary input distinguish two periodic stacks with identical Floquet spectra? Can partition functions at every pair of couplings identify the frustrated plaquettes of a spin glass? Four studies address these questions, digital dephasing control and the Werner endpoint. Three follow-ups extend the results to cubic drift, strips of unbounded length and a seventh Werner cell. Each study includes Lean proofs, independent calculations and a literature record.

## Follow-up results

| Study | Result | Proof and prior art |
| --- | --- | --- |
| Shared cubic clock drift | The full length spectrum is classified for every phase count $q$. The minimum is 16 ticks for one phase, $4q$ for $4\mid q$, and $8q$ otherwise. At their respective shortest lengths, one phase and every even phase count require exactly 10 switches. Three phases require 12. A budget of 18 suffices for every odd phase count and is necessary for eleven phases. | [Length spectrum, switch costs and prior art](records/cubic-followup.md) · [Lean proof](lean/Frontiers/CubicClock.lean) · [Odd-phase bound](lean/Frontiers/CubicSwitchBound.lean) |
| Ising strips of $w\times3$ faces | At width $w=2k+3$ there are at least $8^k$ pairs of frustrations with identical full bivariate partition polynomials, with no geometric orbit shared between pairs. At one coupling point, append each of the eight known frustration columns to the labelled right end. Seven exact partition-function ratios recover both the unknown width and every face sign. Three marked single-bond responses per column give a separate reconstruction from one fourth-order coefficient. | [Collision family, inversion and census](records/strip-followup.md) · [Boundary inversion](lean/Frontiers/IsingStrip.lean) · [Fourth-order response](lean/Frontiers/StripResponse.lean) |
| Seven-cell Werner support | Adding the reverse cell $2\to1$ gives an attained, three-branch formula for the minimum expectation divided by weighted edge energy, at Schmidt rank at most two, for every matched code and copy count in the model. A one-copy qutrit has $Q=0,E=4$, lowering the sharp uniform factor from $1/2$ to zero. | [Sharp formula and equality cases](records/seven-followup.md) · [Lean](lean/Frontiers/WernerSeven.lean) · [Quartic root](lean/Frontiers/SevenThreshold.lean) |

## Original results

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

All ten modules compile with Lean 4.28.0 and its bundled libraries. All 125 public theorems passed the recursive axiom audit. Seven independent Python programs check polynomial divisibility and switch costs, spin-energy multiplicities, boundary responses and matrix partial traces. In this study directory, run `python -X utf8 -B scripts/verify.py followups` for the three extensions. [Lean audit](records/lean-audit.txt) · [Original calculations](records/numerical-check.txt) · [Follow-up calculations](records/followup-check.txt) · [Commands](REPRODUCE.md)

Run these Lean commands from the repository root.

```sh
cd 物理/05-mathematical-physics/lean
lake build
lake env lean -DwarningAsError=true Audit.lean
```

Single-phase spectral-null codes, the trace-equivalent pair, Ising gauge symmetry and the cyclic Choi inequality have documented precedents. Priority of the refinements remains unconfirmed. AI carried out the derivations, formalization, writing and computation in response to the user's research brief. The work has not been peer reviewed. [Prior art and research questions](records/research.md) · [LaTeX sources and bibliography](paper)
