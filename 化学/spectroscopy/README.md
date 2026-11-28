# How many spectral channels preserve the full-grid concentration accuracy?

**Nine of thirteen suffice in the calibrated model below.** Every selection of eight channels has a strictly larger worst-case error, even when the concentration estimator can be nonlinear. The nine-channel result needs a particular choice of wavelengths. There are three optimal nine-channel sets.

## Measurement model

Choose distinct channels in advance from $T=\{-6,-5,\ldots,6\}$. The channel coordinate is measured in line half-widths relative to the target centre. After fixing the optical path and response scales, write the absorbance as

$$
y_t=A_t\theta+e_t,\qquad A_t=\left(\frac1{1+t^2},\frac1{1+(t-3)^2},1,t\right),\qquad
\theta=(c,q,b_0,b_1)^\top.
$$

The target concentration $c$ and interfering concentration $q$ are nonnegative. The two known Lorentz profiles overlap, with centres separated by three half-widths. Both coefficients of the affine baseline are unknown real numbers. At most one selected channel can return an arbitrary reading. On every other channel $|e_t|\le\varepsilon$, with a specified absolute error budget $\varepsilon>0$. This is a synthetic two-line calibration. The result is conditional on these profiles, a common error budget and the specified grid. An instrument with different calibrated responses needs its own design calculation.

For a fixed set $S$ let $R(S)\varepsilon$ be the infimum, over all deterministic estimators supplied with the selected readings, of their worst absolute error in $c$. The worst case ranges over the full parameter domain, the faulty-channel choice and all admissible readings. The answer concerns fixed channel sets. The optimized error factors for each channel budget are

| Selected channels | Smallest $R(S)$ | Optimal sets | Sets with unbounded error |
|---|---|---:|---:|
| 6 | $233359/20064$ | 1 | 36 |
| 7 | $2516/315$ | 4 | 0 |
| 8 | $740/171$ | 1 | 0 |
| 9 | $42772/9891$ | 3 | 0 |
| 10 | $42772/9891$ | 10 | 0 |
| 11 | $42772/9891$ | 10 | 0 |
| 12 | $42772/9891$ | 5 | 0 |
| 13 | $42772/9891$ | 1 | 0 |

The three optimal nine-channel sets consist of $\{-6,-5,-1,0,1,4,5,6\}$ together with **one of $-3,-2,3$**. The best eight-channel design is $\{-6,-5,-1,0,1,3,5,6\}$. Its excess error factor is exactly $592/187929\approx0.00315013$, about 0.073% of the full-grid factor. Comparison with all smaller budgets follows by extending any smaller design to eight channels and ignoring the added readings.

## Why the guarantee applies to every estimator

For $U\subseteq S$ define the strip width for the target coefficient by

$$
H(U)=\sup\{z_1:z\in\mathbb R^4,\ |A_tz|\le1\ \text{for all }t\in U\}.
$$

For every selected set here the exact optimal error factor is

$$
R(S)=\max_{U\subset S,\;|U|=|S|-2} H(U).
$$

**Upper bound.** If two samples fit the same readings, discard each sample's possible bad channel. At least $|S|-2$ jointly good channels remain. On these channels the model predictions differ by at most $2\varepsilon$. Divide their parameter difference by $2\varepsilon$ and choose its sign to bound the difference of their concentrations by $2\varepsilon R(S)$. For a given reading, take the smallest and largest attainable concentrations over the possible faulty channels. The midpoint of those two numbers has error at most $\varepsilon R(S)$ for every compatible sample. Finite extrema are attained because each choice of fault gives a closed polyhedron whose projection onto one concentration coordinate is a polyhedron.

**Lower bound.** Choose a shared set $U$ and any strip-feasible $z$. Construct two samples $\theta_0\pm\varepsilon z$, choosing the common $\theta_0$ large enough to keep both concentrations positive. On $U$ use their mean prediction as the reading. At one of the two remaining channels use the first sample's exact prediction, and at the other use the second sample's. Both samples explain this same data vector with at most one faulty channel each. Their target concentrations differ by $2\varepsilon z_1$. Every output for that data incurs error at least $\varepsilon z_1$ for one of the two samples. This construction also applies to arbitrarily large null directions.

## Finite certificate

For any nonsingular four-channel subset $B\subseteq U$, the first row $a_B$ of $A_B^{-1}$ satisfies $a_B A_B=(1,0,0,0)$. Consequently $H(U)\le\sum_i |a_{B,i}|$. To certify the reverse inequality, the verifier constructs an explicit rational vector $z$, checks all the strips on $U$, and checks $z_1=\sum_i |a_{B,i}|$. This proves equality for each of the **7,799 finite common-channel sets** of sizes four through eleven. On the remaining set $U=\{0,1,2,3\}$ the vector $(1,-1,-9/10,3/5)$ is annihilated by all four rows, producing unbounded error. Counting all subsets of sizes six through thirteen gives **5,812** candidate designs. The verifier evaluates the exact maximum over the two omitted indices for each design, then takes the minimum at each budget. It retains ties using rational equality.

As an independent check, ten Z3 real-arithmetic queries search directly for a vector with $z_1$ strictly larger than the reported bound and at least $|S|-2$ unit strips satisfied. These cover every winning set at budgets six, seven, eight, nine and thirteen. All ten queries return `UNSAT`. The Z3 formulation uses the original measurements and has no input from the four-row contrasts apart from the candidate error factor. [Certificate and estimator](verify.py) · [Arithmetic and solver output](record.txt)

Lean 4.28.0 checks an if-and-only-if criterion for two predictions to admit the same data when each may have one arbitrary fault, the common-channel inequality, the midpoint upper bound, and the lower bound for arbitrary decisions. These four theorems hold over any linearly ordered field under the assumptions in the file. The four-channel rational certificates and design enumeration are checked by Python. [Lean source](../lean/SharpRecovery.lean) · [Axiom audit](lean-record.txt)

## A pair of indistinguishable samples

Set $\varepsilon=1/1000$ absorbance unit. Use $\theta_0=(3/5,3/10,1/5,1/1000)$ and

$$
z=(42772/9891,\;-3280/9891,\;-1207/1099,\;8/3297).
$$

The predictions of $\theta_0\pm\varepsilon z$ differ by at most $2\varepsilon$ on all channels except $-1$ and $0$. Assign the first as the faulty channel for the plus sample and the second for the minus sample. The shared readings constructed in `demo` have the following exact feasible concentration extrema, both on the displayed nine-channel design with extra channel $-3$ and on all thirteen channels.

$$
\left[\frac{1472957}{2472750},\frac{1494343}{2472750}\right]
\approx [0.595675665,\;0.604324335].
$$

The minimax estimate is the midpoint $3/5$, with sharp error $(42772/9891)\varepsilon$. For a different reading, `concentration_interval(observations, epsilon, rows)` computes the attainable endpoints by solving two rational linear programs per possible faulty channel. The interval is the envelope of the feasible concentrations and suffices for the stated guarantee. A noise-free control with $\theta=(5,1,0,0)$ returns the single concentration $5$ on the full grid.

## Reproduce

Run the following commands in this directory with Python 3.10 or later, `z3-solver==4.15.4.0`, and Lean 4.28.0 available on `PATH`.

```sh
python -B verify.py
cd ../lean
lean SharpRecovery.lean
```

## Relation to earlier work

The Beer–Lambert law supplies the proportionality between absorbance and concentration for a calibrated absorber at fixed path length. The two-component model here assumes additive responses and an affine baseline. [IUPAC Gold Book, Beer–Lambert law](https://doi.org/10.1351/goldbook.B00626)

The centre of a feasible output set and worst-case indistinguishable inputs belong to optimal recovery theory. Wang, Sznaier and Dabbene formulated worst-case sensor selection with deterministic bounded measurement errors. Fawzi, Tabuada and Diggavi studied distinguishability when an unknown subset of sensor readings can be arbitrary. The results established here are the exact error at each budget on the specified calibration grid, the matching sample pair and the replayable certificates. Research priority remains open. [Micchelli and Rivlin, *A Survey of Optimal Recovery*, 1977](https://doi.org/10.1007/978-1-4684-2388-4_1) · [Wang, Sznaier and Dabbene, 2013](https://doi.org/10.1109/CDC.2013.6760894) · [Fawzi, Tabuada and Diggavi, 2014](https://doi.org/10.1109/TAC.2014.2303233)
