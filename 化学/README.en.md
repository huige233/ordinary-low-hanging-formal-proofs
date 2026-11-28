# Sharp worst-case bounds for three chemical measurement designs

[中文](README.md) · [English paper](paper/paper-en.pdf) · [中文研究稿](paper/paper-zh.pdf) · [Reproduction](REPRODUCE.md) · [Prior work](records/research.md)

Three experimental decisions admit both an attainable design and a matching impossibility bound under stated instrument and kinetic assumptions.

| Decision | Sharp result | Executable evidence |
| --- | --- | --- |
| When should four measurements distinguish a double decay from any single exponential? | The unique equally spaced design has step about $0.7139052152/k_0$. The symmetric error threshold is about 0.09792527% of the minimum initial total decay amplitude. At the exact threshold the models share an observation. | [Model, proof and sources](kinetics/README.md) · [Design and decision tool](kinetics/design.py) · [Z3 transcript](kinetics/records/verify.txt) |
| Which wavelengths retain concentration precision when one unknown channel can report any value? | With tabulated aqueous oxy/deoxyhemoglobin spectra, 8 of 13 wavelengths attain the full minimax precision and every 7-channel design is worse. For the supplied pair of Lorentzian lines the minimum is 9 of 13. | [Calibrated data and estimator](calibration/README.md) · [General proof and Lorentzian grid](spectroscopy/README.md) · [Lean statements](lean/SharpRecovery.lean) |
| How should fixed quench times be assigned when an aliquot may be lost? | Groups of $f+1$ at geometrically spaced times attain the best surviving-aliquot yield over all fixed allocations. For an eightfold rate range, ±20% timing error and one possible loss, 6 and 7 aliquots both guarantee 21.675657%. A 22% specification requires at least 8. | [Proof and allocation](process/README.md) · [Planner](process/design.py) · [Lean statements](lean/ProcessCover.lean) |

The decay result assumes a slow rate in $[k_0,2k_0]$, a fast rate at least twice the slow rate, component fractions between one quarter and three quarters, and an unknown nonnegative constant offset. With $k_0=0.1$ per minute and initial amplitude at least 1,000 units, read at approximately 0, 7.139, 14.278 and 21.417 minutes. The error must be strictly below the exact threshold, approximately 0.97925 signal units. The proof treats the continuous parameter ranges and arbitrary faster rates. [Root isolation and counterexample checks](kinetics/verify.py)

The hemoglobin instance assumes a 1 cm path, affine baseline and fixed extinction coefficients. With good-channel errors at most 0.001 absorbance unit, one optimal design uses 540, 544, 548, 564, 576, 580, 584 and 588 nm. It guarantees an oxyhemoglobin error of about 0.22430909 µM. Each of the two response families has an independent exact search over 5,812 designs. The extinction data are tabulated measurements. The estimator demonstration uses synthetic readings with a known true concentration. [Calibration record](calibration/record.txt) · [Source table](https://omlc.org/spectra/hemoglobin/summary.html)

The quench result assumes a closed consecutive first-order reaction with rates $\lambda,r\lambda$, $\lambda\in[L,U]$, $0<r\le2$. Each aliquot's timing error may vary independently. A packing bound gives the minimum sample budget even for unequal or interlaced allocations. The code checks the counting and coverage lemmas and the exact 22% example. The analytic connection to the kinetic differential equations is given in the paper. [Solver transcript](process/verification.txt) · [Lean audit](process/lean-audit.txt)

Research priority across these design specializations and performance on physical instruments require independent evaluation. The repository gives the assumptions, exact statements, proof boundaries and executable certificates for each result.
