# How far back must a one-bit quantizer remember?

Author dIHlHIb. The text, proofs and programs were written and checked with extensive AI assistance. **No human has reviewed this work.**

## Limits first

* The feedback filter has finitely many real coefficients and starts with zero past errors. The bit is +1 or −1. The input may be **any** sequence with `|x[n]| <= 1-e`. Here `0 < e <= 0.1`, so the peak ranges from 0.9 inclusive to 1 exclusive.
* **Safety** requires `|v[n]| <= 1` for every sample of every legal input. A single violation counts as overload. It need not imply divergence. The result holds for either sign convention at zero.
* The bounds concern the last nonzero delay. They do not determine the exact minimum in general or measure the number of stored variables in a recursive implementation. They give no signal-to-noise guarantee. Restricting the input class or relaxing the error limit changes the problem.
* Priority is provisional. The full text of Güntürk's 2003 paper was unavailable for this review.

## Result

With feedback `w[n] = sum_{j=1}^L h[j] v[n-j]`, set

    y[n] = x[n]+w[n],    q[n] = sign(y[n]),    v[n] = y[n]-q[n].

Order at least `r` means that `1-sum h[j] z^j` has a zero of multiplicity at least `r` at one. Equivalently, the coefficients extrapolate every polynomial of degree below `r` from the delays to zero. For integer `r >= 2`, put `d=r-1`. The smallest safe last delay satisfies

    1 + ceil((2d²/e)(2-19e)/(2+26e)) <= L(r,e)
                                      <= 1 + ceil((2d²/e)(1+e/5)).

As the peak approaches one, the required delay is asymptotic to **`2(r-1)²/e`**, uniformly in the order. A construction with just `r` nonzero coefficients attains the upper endpoint. Allowing more taps cannot improve the leading constant. The construction also tolerates any initial errors of magnitude at most one, so a zero start gives no leading-order saving.

For any filter of order at least `r` with last delay `L` below the lower bound, some legal input overloads it within **`L+7` samples from rest**. [Proof and construction](PROOF.md)

| Order | Peak | No safe filter below | Safe filter exists at |
|---:|---:|---:|---:|
| 2 | 0.99 | 162 | 202 |
| 3 | 0.99 | 642 | 803 |
| 3 | 0.999 | 7,824 | 8,003 |
| 5 | 0.999 | 31,291 | 32,008 |

## Why the lower bound needs a trajectory argument

Write `H=sum |h[j]|`. The familiar sufficient condition `H <= 1+e` follows by induction. Under that extra constraint, extrapolating the Chebyshev polynomial used in the proof gives `1+2d²/(L-1) <= H <= 1+e` immediately. Some safe zero-start filters violate that constraint, as the examples at the end of the proof show. The lower bound therefore uses reachable errors and the order requirement.

## Three close precedents

* [Güntürk, One-bit sigma-delta quantization with exponential accuracy (2003)](https://doi.org/10.1002/cpa.3044) gives a family of one-bit schemes. The quadratic growth result attributed to it below was checked through the later paper.
* [Deift, Güntürk and Krahmer, An Optimal Family of Exponentially Accurate One-Bit Sigma-Delta Quantization Schemes (2011)](https://arxiv.org/pdf/1001.5079) use the absolute-sum condition in equations (28)–(30). They credit the earlier work with at least quadratic growth of support diameter under those feasibility conditions and study filters with minimal support size.
* [Joy, Krahmer and Lupoli, On Trajectory-Based Stability Analysis for 1-bit Sigma-Delta Quantization and its Application to the Second-Order Case (2026)](https://arxiv.org/pdf/2605.17127) obtain order-two stability at lengths of order `1/sqrt(e)` for sufficiently oversampled band-limited signals. Their Theorem 4.22 allows an error bound above one in the improved regime.

I found no earlier statement in these sources of the uniform lower bound from zero under the unit error limit alone.

## Reproduce the numbers

    python3 check.py
    python3 check.py bound 3 0.99

The default run prints the four rows and checks 48 upper-bound constructions at orders 2 through 9. Floating point proposes rounded nodes. Integer sign tests at half-integers verify the rounding, and rational arithmetic checks the moment equations and the absolute-sum condition.

The run also tests 1,000 sampled short filters at orders 2 through 5. Repeats are possible. It builds an input, removes ties and replays it with both fixed tie conventions using exact fractions. Separate safe order-two examples exercise all six tests and their summed inequality, and other examples illustrate safety beyond the absolute-sum condition. Finite checks cannot establish the general theorem.

[Core.lean](Core.lean) checks four finite steps in Lean 4.19.0 with the standard library. Run `lean Core.lean`. On integer scales (hence for rationals after clearing denominators) it proves the one-step interval claim, the six-term deficit estimate, cancellation in the summed bounds and the final elimination of the negative mass. It assumes the displayed input inequalities of each lemma. A full formalization is beyond a one-hour effort without Mathlib. The real trajectory construction, limit argument and polynomial estimates remain paper proofs.

Code is MIT licensed. Text is CC BY 4.0. See [LICENSE](LICENSE).
