"""Zero-start delay bound. Author dIHlHIb. AI-assisted. No human review.

For sampled filters below the lower bound, construct legal inputs from zero
state and replay them under both sign conventions. For the upper bound,
check the moments and the sufficient condition exactly.

        python3 check.py [TRIALS]         fixed seed, 1000 trials by default
        python3 check.py bound ORDER PEAK  bounds on the last delay, e.g. bound 3 0.99
"""
import sys, random
from fractions import Fraction as F
from itertools import product
from math import ceil, pi, sin


def interp(nodes):
    h = {}
    for a in nodes:
        c = F(1)
        for b in nodes:
            if b != a:
                c *= F(b, b - a)
        h[a] = c
    return h


def cheb(d, x):
    a, b = F(1), x
    for _ in range(d - 1):
        a, b = b, 2 * x * b - a
    return b if d else a


def lower(d, e):                       # smallest N = L-1 not excluded
    return ceil(2 * d * d / e * (2 - 19 * e) / (2 + 26 * e))


def upper(d, e):
    return ceil(2 * d * d / e * (1 + e / 5))


def rounded_nodes(d, N):
    # Floating point suggests integers only. Prove each interior rounding
    # by bracketing a zero of U_(d-1) in its half-unit interval. There are
    # d-1 disjoint intervals and exactly d-1 roots.
    def derivative_sign(twice_offset):
        x = N - twice_offset
        a, b = 0, 1
        for _ in range(d - 1):
            a, b = b, 2 * x * b - N * N * a
        return b

    nodes = [1 + round(N * sin(i * pi / (2 * d)) ** 2) for i in range(d + 1)]
    assert nodes[0] == 1 and nodes[-1] == N + 1
    assert all(y-x >= 2 for x, y in zip(nodes, nodes[1:]))
    for j in nodes[1:-1]:
        left = derivative_sign(2*(j-1)-1)
        right = derivative_sign(2*(j-1)+1)
        assert left * right <= 0
    return nodes


class Path:
    """Relaxed run at peak 1-e2: either bit is allowed when the comparator input is 0."""

    def __init__(self, h, e2):
        self.h, self.e, self.v, self.q, self.x, self.over = h, e2, [], [], [], False

    def w(self):
        n = len(self.v)
        return sum(c * self.v[n - j] for j, c in self.h.items() if j <= n)

    def push(self, x, q):
        y = self.w() + x
        assert abs(x) <= 1 - self.e and q * y >= 0
        self.x.append(x)
        self.q.append(q)
        self.v.append(y - q)
        self.over |= abs(y - q) > 1

    def into(self, lo, hi):
        """Reach an error in [lo,hi], a closed interval of length 2e, or overload."""
        w, e = self.w(), self.e
        if abs(w) > 1 + e:
            s = 1 if w > 0 else -1
            return self.push(s * (1 - e), s)
        for q in (1, -1):              # v = w + x - q reaches w-q-(1-e) .. w-q+(1-e)
            a, b = max(lo, w - q - (1 - e)), min(hi, w - q + (1 - e))
            if a <= b:
                v = F(round((a + b) / 2 * 10 ** 9), 10 ** 9)   # short decimals keep the arithmetic small
                v = v if a <= v <= b else (a + b) / 2
                return self.push(v - w + q, q)
        raise AssertionError('interval not reachable: proof step fails')

    def test(self):
        """One sample at the peak on the side of w."""
        s = 1 if self.w() > 0 else -1
        self.push(s * (1 - self.e), s)


def attack(h, L, d, e2):
    """Return a relaxed overloading path or None."""
    p = Path(h, e2)                    # 1. align all errors with the signs of the taps
    for k in range(L, 0, -1):
        s = 1 if h.get(k, 0) >= 0 else -1
        p.into(*((1 - 2 * e2, F(1)) if s > 0 else (F(-1), -1 + 2 * e2)))
        if p.over:
            return p, 'sign'
    p.test()
    if p.over:
        return p, 'sign'
    p = block(h, L, d, e2)
    return (p, 'block') if p.over else None


def block(h, L, d, e2):
    N = L - 1                          # 2. Chebyshev profile, then six tests
    P = [None] + [cheb(d, 1 - F(2 * (j - 1), N)) for j in range(1, L + 1)]
    p = Path(h, e2)
    for k in range(L - 1, 0, -1):
        M = max(P[k + 1:min(L, k + 6) + 1])
        a = max(-1 + 4 * e2, min(1 - 6 * e2, M))
        p.into(a, a + 2 * e2)
        if p.over:
            return p
    w = p.w()
    if abs(w) > 1 - e2:
        p.test()
        return p
    p.push(-w, -1)
    for _ in range(6):
        if p.w() <= 1 - e2:
            p.into(1 - 2 * e2, F(1))
        else:
            p.push(1 - e2, 1)
        if p.over:
            return p
    return p


def replay(h, A, xs, tie):
    v = []
    for n, x in enumerate(xs):
        assert abs(x) <= A
        y = x + sum(c * v[n - j] for j, c in h.items() if j <= n)
        q = 1 if y > 0 or (y == 0 and tie > 0) else -1
        v.append(y - q)
        if abs(y) > 2:
            return n + 1
    return None


def strict(p, h, e):
    """Keep half the smaller of the input and relative overload margins."""
    peak = 1 - e
    last = abs(p.v[-1])
    assert last > 1
    s = min(peak - max(map(abs, p.x)), (last - 1) / last) / 2
    assert 0 < s < 1 and (1 - s)*last > 1
    xs = [(1 - s) * x + s * q for x, q in zip(p.x, p.q)]
    assert replay(h, peak, xs, 1) == replay(h, peak, xs, -1) == len(xs)
    return len(xs)


def random_filter(r, d, N):
    """Order d+1 filter with last delay <= N+1 and moderate absolute sum."""
    kind = r.choice(['cheb', 'jitter', 'mix', 'dense'])
    base = [1 + round(N * sin(i * pi / (2 * d)) ** 2) for i in range(d + 1)]
    if kind == 'cheb':
        return kind, interp(base)
    out, weight = {}, F(0)
    terms = {'jitter': 1, 'mix': 3, 'dense': 12}[kind]
    for _ in range(terms):
        while True:
            b = sorted({min(N + 1, max(1, x + (r.randint(-3, 3) if 0 < i < d else 0))) for i, x in enumerate(base)})
            if len(b) == d + 1:
                break
        u = F(r.randint(1, 9))
        weight += u
        for j, c in interp(b).items():
            out[j] = out.get(j, 0) + u * c
    return kind, {j: c / weight for j, c in out.items() if c}


def all_six():
    # Equality b=e for r=2 and H=1+e. No early overload.
    for N in (20, 21, 32, 50, 100):
        L, e = N + 1, F(2, N)
        h = {1: 1+e/2, L: -e/2}
        p = block(h, L, 1, e)
        assert not p.over and len(p.x) == L+6
        C = sum(1-v for v in p.v[-6:])
        W = sum(v+q-x for v, q, x in zip(p.v[-6:], p.q[-6:], p.x[-6:]))
        m = e/2
        assert 6*(1+e-13*e*m)-(1+m)*C <= W <= 6*(1+e)-C
        assert 0 <= C <= 12*e
    print("complete six-test blocks at b=e:", 5)


def exception():
    for N in (40, 50, 100):
        a = F(1, N)
        e = 4*a/(1+a/(1+2*a))
        h = {1: 1+2*a, 2: -a, N: -a}
        assert sum(h.values()) == 1 and sum(j*v for j,v in h.items()) == 0
        H = sum(map(abs, h.values()))
        assert H > 1+e and H-a*e/(1+2*a) == 1+e
        for signs in product((-1, 1), repeat=6):
            xs = [s*(1-e) for s in signs] * (N//6+2)
            for tie in (-1, 1):
                assert replay(h, 1-e, xs, tie) is None
    print("examples with H > 1+e checked at delays 40, 50, 100")


def main(trials):
    for r, peak in ((2, '0.99'), (3, '0.99'), (3, '0.999'), (5, '0.999')):
        show(r, peak)
    all_six()
    exception()
    n = 0                              # B. matching filters, exact
    for d in range(1, 9):
        for e in (F(1, 10), F(1, 13), F(1, 30), F(1, 100), F(1, 1000), F(1, 100000)):
            N = upper(d, e)
            nodes = rounded_nodes(d, N)
            h = interp(nodes)
            assert max(nodes) == N + 1 and all(sum(c * j ** k for j, c in h.items()) == (k == 0) for k in range(d + 1))
            assert sum(map(abs, h.values())) <= 1 + e
            assert lower(d, e) <= N
            n += 1
    print('matching filters checked exactly:', n, 'orders 2..9', flush=True)
    r, seen, worst = random.Random(11), {}, 0
    while sum(seen.values()) < trials:
        d = r.choice([1, 1, 2, 2, 3, 4])
        e = F(1, r.choice([20, 25, 30, 40, 60] if d < 3 else [15, 20, 25]))
        N = lower(d, e) - 1 if r.random() < .6 else r.randint(max(d, lower(d, e) // 2), lower(d, e) - 1)
        if N < max(2, d * d) or N > 330:
            continue
        kind, h = random_filter(r, d, N)
        L = N + 1
        assert max(h) <= L and all(sum(c * j ** k for j, c in h.items()) == (k == 0) for k in range(d + 1))
        # Use a smaller peak, checking that the strict violation persists.
        e2 = e * (1 + F(1, 10 ** 6))
        while N >= lower(d, e2):
            e2 = (e + e2)/2
        assert e < e2 < F(2, 19)
        got = attack(h, L, d, e2)
        if got is None:
            print('NO OVERLOAD FOUND', d, e, N, kind, h)
            sys.exit(1)
        p, how = got
        m = strict(p, h, e)
        assert m and m <= max(h) + 7, (m, L)
        worst = max(worst, m - L)
        key = (d + 1, how)
        seen[key] = seen.get(key, 0) + 1
    print('filters below the bound, all overloaded from zero:', sum(seen.values()), seen, 'latest overload at L +', worst, flush=True)


def show(order, peak):
    d, e = order - 1, 1 - F(peak)
    if d < 1 or not 0 < e <= F(1, 10):
        sys.exit('needs order >= 2 and 0.9 <= peak < 1')
    print('order', order, 'peak', peak)
    print('no safe filter has a last delay below', 1 + lower(d, e))
    print('a safe filter exists with last delay ', 1 + upper(d, e))


if __name__ == '__main__':
    if not __debug__:
        sys.exit("enable assertions for this check")
    if len(sys.argv) == 4 and sys.argv[1] == 'bound':
        show(int(sys.argv[2]), sys.argv[3])
    elif len(sys.argv) == 1 or (len(sys.argv) == 2 and sys.argv[1].isdigit() and int(sys.argv[1]) > 0):
        main(int(sys.argv[1]) if len(sys.argv) > 1 else 1000)
        print('PASS')
    else:
        sys.exit("usage: python3 check.py [TRIALS | bound ORDER PEAK]")
