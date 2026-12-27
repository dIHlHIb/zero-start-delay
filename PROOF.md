# Last delay from a zero start

Author dIHlHIb. Written and checked with extensive AI assistance. No human has reviewed this work.

## Model and theorem

Take a real finite filter with last nonzero tap at delay `L`. All errors before the first sample are zero. At each sample set

    w[n] = sum_{j=1}^L h[j] v[n-j],      y[n] = x[n]+w[n],
    q[n] = sign(y[n]),                   v[n] = y[n]-q[n].

The bit at zero is either +1 or −1. Inputs are arbitrary with `|x[n]| <= 1-e`. Safety means `|v[n]| <= 1` at every sample of every such input, equivalently `|y[n]| <= 2`. For integer `r >= 2` put `d = r-1`. Order at least `r` means

    sum h[j] P(j) = P(0)   for every polynomial of degree at most d.      (M)

Equivalently `1-sum h[j] z^j` is divisible by `(1-z)^r`. Evaluate its derivatives through order `d` at one and use the falling factorial basis. Thus `x-q` is an r-fold difference of a finite filtering of `v`. Also `L >= r`, since the polynomial has constant term 1.

**Theorem.** For `0 < e <= 1/10` the least last delay `L(r,e)` of a safe filter of order at least `r` satisfies

    1 + ceil((2d²/e)(2-19e)/(2+26e)) <= L(r,e)
                                      <= 1 + ceil((2d²/e)(1+e/5)).

Any order-at-least-`r` filter shorter than the lower bound admits an input causing strict overload from rest within `L+7` samples, where `L` is its own last delay. The upper endpoint is feasible with exactly `r` nonzero taps. In particular `e(L(r,e)-1)/(2d²)` lies between `(2-19e)/(2+26e)` and `1+e/5+e/(2d²)`. Both tend to 1 uniformly in `r`.

## Lower bound

Assume no input overloads the filter during its first `L+7` samples. We use fresh starts for two different inputs.

**Ties and the endpoint.** First allow a free bit at each zero and work at the smaller peak `1-e'`, where `e < e' < 2/19`. A relaxed finite path with a strict overload there would give a strict overload at the original peak for either tie rule. Indeed, replace each input by `(1-s)x + s q` for the path's chosen bits, with `0 < s < 1`. By induction the new feedback is `(1-s)w`, the new comparator value is `(1-s)y+s q` of strict sign `q`, and the new error is `(1-s)v`. For sufficiently small `s` the overload persists and the new peak is at most `1-e'+s e' <= 1-e`.

In the rest of the lower-bound calculation write `e` for the **temporary** margin `e'`. We use only `0 < e < 2/19`. At the end take the limit back to the specified margin before rounding to an integer.

**One step.** At any reachable point where one more sample fits in the horizon, `|w| <= 1+e`. Otherwise the peak input with the sign of `w` overloads immediately. For a proposed error `v` in `[-1,1]` the input `v+q-w` is legal for one of the two bits precisely when

    w-2+e <= v <= w-e    or    w+e <= v <= w+2-e.

The sign is automatic since `q(v+q) >= 0`. Every closed interval `[a,a+2e]` inside `[-1,1]` contains a reachable error. If `a <= w-e`, take `max(a,w-2+e)`. Otherwise take `max(a,w+e)`. The endpoints fit by `|w| <= 1+e`. Call this fact (R).

**First path.** Write `h=h⁺-h⁻` for the positive and negative parts, `m=sum h⁻[j]`, and `H=sum |h[j]|`. From (M), `sum h⁺[j]=1+m` and `H=1+2m`. Starting at time `-L` and advancing to `-1`, use (R) to put `v[-j]` within `2e` of the sign of `h[j]` (either endpoint for a zero tap). Testing at time zero gives `(1-2e)H <= w[0] <= 1+e`. Hence

    m <= 3e / (2(1-2e)).                                                 (1)

**Polynomial.** Put `N=L-1`, `b=2d²/N`, and `P_j=T_d(1-2(j-1)/N)`, where `T_d(cos θ)=cos(dθ)`. Our goal is `b(2-19e) <= e(2+26e)`. This holds if `b<e`, so suppose `b>=e`.

On `1 <= j <= L`, `|P_j| <= 1`, `P_1=1`, and adjacent values differ by at most `b`. Indeed `T'_d(cos θ)=d sin(dθ)/sin θ` has magnitude at most `d²` and `T'_d(1)=d²` by continuity. For `a=arcosh(1+2/N)`, the Chebyshev recurrence gives `P_0=cosh(da)`. Comparing the even power series gives `P_0-1 >= d²(cosh(a)-1)=b`.

**Second path.** Start at time `1-L`, so `v[-L]=0`. For `k=L-1,...,1` define

    M_k = max {P_{k+t} : 1 <= t <= 6, k+t <= L},
    a_k = max(-1+4e, min(1-6e, M_k)).

Use (R) to put `v[-k]` in `[a_k,a_k+2e]`. These errors have magnitude at most `1-4e`. By (1),

    |w[0]| <= (1-4e)(1+e)/(1-2e) <= 1-e.

Take `x[0]=-w[0]` and bit `-1`, so `v[0]=1`.

For `t=1,...,6` produce `v[t]=1-c_t` with

    0 <= c_t <= 2e,             c_t <= 1+e-w[t].

If `w[t] <= 1-e`, use (R) on `[1-2e,1]`. Otherwise `x[t]=1-e` gives bit +1 and `c_t=1+e-w[t]`.

**Comparing the six samples.** Put `u_s=v[s]` for negative `s` and `u_s=1` otherwise. For each delay `j` and each of the six times,

    u_{t-j} <= P_j + D,                     D = 2e + 5b,
    u_{t-j} >= min(1-6e,P_j)               if t < j.

For `t<j`, `P_j <= M_{j-t} <= P_j+5b`. Clipping at the lower endpoint can raise the upper estimate to `-1+6e <= P_j+D`, since `b>=e`. For `t>=j`, use `1-P_j <= (j-1)b <= 5b`.

Define `F_j=(1-P_j)/(b(j-1))`, filling in `F_1=1` by the derivative at 1. This is a polynomial of degree `d-1`. The adjacent-value bound gives `0 <= F_j <= 1` on the delays, and `F_0=(P_0-1)/b >= 1`. From (M), `sum h⁺[j] F_j >= F_0 >= 1`, so

    sum h⁺[j] (1-F_j) <= m.                                              (2)

The mean of `u_{t-j}` over the six times is at least `P_j-6e(1-F_j)`. Indeed only `l=min(6,j-1)` deficits `1-u_{t-j}` can be nonzero, each at most `max(6e,1-P_j)`. If `1-P_j >= 6e` the mean is at least `P_j`. Otherwise it is at least `1-le`. Since `1-P_j=b(j-1)F_j >= le F_j`, its shortfall from `P_j` is at most `le(1-F_j)`.

**Adding the feedback.** Write `C=sum_{t=1}^6 c_t` and extend `c_s=0` for `s<=0`. In `w[t]` substitute `v[t-j]=u_{t-j}-c_{t-j}`. The total subtracted over all times is at most `sum_j h⁺[j] C=(1+m)C` because each shifted sum of corrections is at most `C`. For the remaining terms use the mean lower bound on positive taps, the upper bound `P_j+D` on negative taps, (M) for `P`, and (2). This gives

    6(P_0-6em-mD) - (1+m)C <= sum_{t=1}^6 w[t] <= 6(1+e)-C.

Since `0 <= C <= 12e`,

    1+b <= P_0 <= 1+e + m(6e+D+2e) = 1+e + m(10e+5b).

Apply (1) to get `2(1-2e)(b-e) <= 3e(10e+5b)`, or `b(2-19e) <= e(2+26e)`.

The first path uses at most `L+1` samples, the second `(L-1)+1+6=L+6`. Both fit the stated horizon. Return to the original notation and let `e'` decrease to `e` in the last polynomial inequality. Substituting `b=2d²/N` and using integrality of `N` proves the lower bound and the overload assertion.

## Upper bound

If `H <= 1+e`, induction gives `|w| <= H`, `|y| <= 2` and `|v| <= 1`, even with arbitrary initial errors of magnitude at most one.

Take `N=ceil((2d²/e)(1+e/5))` and `b=2d²/N <= e/(1+e/5)`. Round the nodes `1+N sin²(iπ/(2d))`, `0 <= i <= d`, to nearest integers `n_i` (either choice at a tie). Consecutive gaps before rounding are

    N sin((2i+1)π/(2d)) sin(π/(2d)) >= N sin²(π/(2d)) >= N/d² >= 20,

using the chord bound for sine. We have distinct nodes, `n_0=1`, `n_d=N+1`. Set all other taps to zero and take

    h[n_i] = product_{k != i} n_k/(n_k-n_i).

These are the Lagrange interpolation weights at zero, so (M) holds. They are nonzero with signs `(-1)^i` and `h[1] >= 1`.

Use the same polynomial `P` with this `N`. At the original nodes its values are `(-1)^i` and its derivative vanishes at interior nodes. On the interval `|P''| <= b²`. For example, `sin(dθ)/sin θ` is the sum of `cos((d-1-2j)θ)` for `0 <= j < d` by the geometric series. Thus `T'_d` is `d` times a sum of `d` Chebyshev polynomials of degree at most `d-1`. The first derivative estimate above gives `|T''_d| <= d⁴`, then scale by `(2/N)²`.

Taylor's formula bounds the loss at each rounded interior node by `b²/8`. Both ends stay fixed and the total interior absolute weight is at most `H-1`. Hence (M) gives

    P_0 >= H - (b²/8)(H-1).

On the other hand, `cosh(a) >= 1+a²/2` gives `da <= sqrt(2b)` for `a=arcosh(1+2/N)`. In the series for `cosh(sqrt(2b))-1` the first term is `b` and subsequent ratios are at most `b/6`. Consequently

    P_0 <= 1 + b/(1-b/6),
    H-1 <= b/((1-b/6)(1-b²/8)) <= b/(1-b/5) <= e.

The middle inequality uses `b/6+b²/8 <= b/5` for `0 < b <= 1/10`. This proves feasibility.

## A safe filter outside the sufficient condition

Take an integer `N >= 40`, put `a=1/N`, and set `h[1]=1+2a`, `h[2]=h[N]=-a` with all other taps zero. The sum is one and the first moment vanishes. Here `H=1+4a`, yet the filter is safe at

    e = 4a/(1+a/(1+2a)) < 4a.

To prove it, assume past errors have magnitude at most one. At the first sample `w=0`. Thereafter put `s=1+v[n-2]`, including the zero past. Dropping a nonnegative term gives

    H-w[n] >= (1+2a)(1-v[n-1]) + a s.

If `s >= e/(1+2a)`, the last term suffices to give a shortfall at least `ae/(1+2a)`. Otherwise `w[n-1] <= -1+(1+2a)s < -(1-e)`. The previous bit was −1, and `1-v[n-1] >= e-(1+2a)s`. The resulting lower bound `(1+2a)(e-(1+2a)s)+as` decreases in `s` up to the same shortfall at the endpoint. Therefore `w[n] <= 1+4a-ae/(1+2a)=1+e`. Negating inputs, bits and errors gives the other side since the argument allows either bit at ties. Induction proves safety.
