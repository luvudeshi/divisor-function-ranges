"""Reference implementation (exact integers) of the certified checker, for both
the unitary divisor function sigma*_{-r} and the ordinary sigma_{-r}, r = a/b.

Real numbers are bounded by integers over the scale S:
  L(m) = floor(S * m^(-a/b)),  certified by  L^b m^a <= S^b < (L+1)^b m^a.
Each small prime p <= P contributes a list of "options" (lo_l, lo_h, hi_l, hi_h)
(bounds, scale S, for the real pair (lo, hi)); a flat item is a choice of one option
per small prime; its interval is [prod lo, prod hi * Tail_P].
"""
import sys
from math import isqrt

def primes_upto(n):
    s = bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,isqrt(n)+1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]

def iroot(n, k):
    if n < 2: return n
    x = 1 << ((n.bit_length() + k - 1) // k)
    while True:
        y = ((k-1)*x + n // x**(k-1)) // k
        if y >= x: break
        x = y
    while x**k > n: x -= 1
    while (x+1)**k <= n: x += 1
    return x

class Ctx:
    def __init__(self, a, b, S):
        self.a, self.b, self.S = a, b, S
        self.Sb = S**b
        self.cache = {}
    def L(self, m):
        if m not in self.cache:
            L = iroot(self.Sb // m**self.a, self.b)
            assert L**self.b * m**self.a <= self.Sb < (L+1)**self.b * m**self.a
            self.cache[m] = L
        return self.cache[m]

def cdiv(x, y): return -((-x)//y)

def tail_bounds(c, kind, P, X):
    """integer bounds tLo <= S*Tail_P <= tHi  (requires r >= 4 for the remainder 1 + X^-3)."""
    S = c.S
    Q = [q for q in primes_upto(X) if q > P]
    lo_num = 1; hi_num = 1
    for q in Q:
        Lq = c.L(q)
        if kind == 'U':
            lo_num *= (S + Lq); hi_num *= (S + Lq + 1)
        else:
            lo_num *= (S + Lq + Lq*Lq//S); hi_num *= cdiv(S*S, S - Lq - 1)
    n = len(Q)
    tLo = lo_num // S**(n-1)
    tHi = cdiv(hi_num * (X**3 + 1), S**(n-1) * X**3)
    # the inequalities the Lean checker verifies:
    assert tLo * S**n <= S * lo_num
    assert tHi * S**n * X**3 >= S * hi_num * (X**3 + 1)
    return tLo, tHi, Q

def options(c, kind, p, A, tLo):
    """options for the small prime p with cutoff A; returns None if the merge condition fails."""
    S = c.S
    if kind == 'U':
        assert A >= 1
        L = [None] + [c.L(p**i) for i in range(1, A+2)]
        if not (S + L[A] + 1) * S <= (S + L[A+1]) * tLo: return None
        return [(S, S, S + L[A], S + L[A] + 1)] + [(S+L[e], S+L[e]+1, S+L[e], S+L[e]+1) for e in range(1, A)]
    else:
        L = [None] + [c.L(p**i) for i in range(1, A+2)]
        lo = [S]; hi = [S]
        for i in range(1, A+2):
            lo.append(lo[-1] + L[i]); hi.append(hi[-1] + L[i] + 1)
        if not hi[A+1] * S <= lo[A] * tLo: return None
        wlo = S*S // (S - L[1]); whi = cdiv(S*S, S - L[1] - 1)
        return [(lo[e], hi[e], lo[e], hi[e]) for e in range(A)] + [(lo[A], hi[A], wlo, whi)]

def flat(optlists):
    items = [(1, 1, 1, 1)]
    for os in reversed(optlists):
        items = [(o[0]*b[0], o[1]*b[1], o[2]*b[2], o[3]*b[3]) for b in items for o in os]
    return items

def sweep(items):
    """items: (xl, xh, yl, yh) on a common scale, any order (sorted here by xl).  Returns (#chains, min gap, min overlap)."""
    items = sorted(items)
    it = items[0]
    count = 1; sep = 0; fx = it[1]; ry = it[2]; ryh = it[3]
    assert it[0] > 0
    mg = None; mo = None
    for (xl, xh, yl, yh) in items[1:]:
        if sep < xl and xh <= ry and fx <= yl:
            mo = ry - xh if mo is None else min(mo, ry - xh)
            ry = max(ry, yl); ryh = max(ryh, yh)
        elif ryh < xl:
            mg = xl - ryh if mg is None else min(mg, xl - ryh)
            count += 1; sep = ryh; fx = xh; ry = yl; ryh = max(ryh, yh)
        else:
            return None, mg, mo
    return count, mg, mo

def certify(kind, a, b, P=19, X=1200, S=10**20, cuts=None, verbose=True):
    c = Ctx(a, b, S)
    tLo, tHi, Q = tail_bounds(c, kind, P, X)
    small = [p for p in primes_upto(P)]
    optlists = []; A_used = []
    for i, p in enumerate(small):
        if cuts is not None:
            A = cuts[i]; os = options(c, kind, p, A, tLo); assert os is not None, ("merge fails", p, A)
        else:
            A = 1 if kind == 'U' else 0
            while True:
                os = options(c, kind, p, A, tLo)
                if os is not None: break
                A += 1
        optlists.append(os); A_used.append(A)
    items = flat(optlists)
    k = len(small)
    scaled = [(xl*S, xh*S, yl*tLo, yh*tHi) for (xl, xh, yl, yh) in items]
    N, mg, mo = sweep(scaled)
    sc = S**(k+1)
    res = dict(kind=kind, r=f"{a}/{b}", N=N, flat=len(items), cuts=A_used, tLo=tLo, tHi=tHi,
               min_gap=(mg/sc if mg else None), min_overlap=(mo/sc if mo else None))
    if verbose: print(res)
    return res, c

def density_check(a, b, S=10**20, lo=23, bound=1152, X=1400):
    """for every prime lo <= q < bound: sum of L over the primes in (q, X] is >= L(q)+1."""
    c = Ctx(a, b, S)
    ps = [q for q in primes_upto(X) if q >= lo]
    suffix = 0; worst = None
    for q in reversed(ps):
        if q < bound:
            assert suffix >= c.L(q) + 1, ("density fails", q)
            ratio = suffix / (c.L(q) + 1)
            worst = ratio if worst is None else min(worst, ratio)
        suffix += c.L(q)
    return worst

if __name__ == "__main__":
    for kind in ('U', 'O'):
        for (a, b) in [(431, 100), (108, 25)]:
            certify(kind, a, b)
    print("density (r=108/25), worst ratio:", density_check(108, 25))
    # Bertrand-type inequality used for n >= 1152:  1152 * 2304^(48+19) * 4^(2*1152/3) <= 4^1152
    print("bertrand-type ineq at 1152:", 1152 * 2304**67 * 4**768 <= 4**1152, " 2^58 <= 5^25:", 2**58 <= 5**25)
