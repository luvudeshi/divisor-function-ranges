"""Rigorous (exact integer arithmetic) certificate for N*(-a/b), mirroring the Lean checker.

All real quantities are bounded by integers over a fixed scale S.
For an integer m >= 2,  L(m) = floor(S * m^(-a/b)),  certified by  L^b m^a <= S^b < (L+1)^b m^a.
"""
import sys, json
from math import isqrt

def primes_upto(n):
    s = bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,isqrt(n)+1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]

def iroot(n, k):
    """floor(n^(1/k)) for big ints"""
    if n < 2: return n
    x = 1 << ((n.bit_length() + k - 1) // k)
    while True:
        y = ((k-1)*x + n // x**(k-1)) // k
        if y >= x: break
        x = y
    while x**k > n: x -= 1
    while (x+1)**k <= n: x += 1
    return x

class Cert:
    def __init__(self, a, b, S, small, X):
        self.a, self.b, self.S, self.small, self.X = a, b, S, small, X
        self.P = max(p for p, A in small)
        self.Sb = S**b
        self.Lcache = {}
    def L(self, m):
        if m not in self.Lcache:
            a, b, S = self.a, self.b, self.S
            L = iroot(self.Sb // m**a, b)
            # fix-up so that L^b m^a <= S^b < (L+1)^b m^a exactly
            while L**b * m**a > self.Sb: L -= 1
            while (L+1)**b * m**a <= self.Sb: L += 1
            assert L**b * m**a <= self.Sb < (L+1)**b * m**a
            self.Lcache[m] = L
        return self.Lcache[m]
    def tail(self):
        S = self.S
        Q = [q for q in primes_upto(self.X) if q > self.P]
        lo = S; hi = S
        for q in Q:
            Lq = self.L(q)
            lo = lo * (S + Lq) // S
            hi = -((-hi * (S + Lq + 1)) // S)
        rho = self.X * (self.L(self.X) + 1)          # >= S * X^(1-r)
        assert rho <= S
        hi = -((-hi * (S + 2*rho)) // S)
        return lo, hi, Q
    def run(self):
        S = self.S
        tLo, tHi, Q = self.tail()
        # merge conditions
        for p, A in self.small:
            assert (S + self.L(p**A) + 1) * S <= (S + self.L(p**(A+1))) * tLo, ("merge fails", p, A)
        flat = [(1, 1, 1, 1, 1, 1)]   # xlo, xhi, ylo, yhi, n, m labels
        for p, A in self.small:
            new = []
            LA = self.L(p**A)
            for (xl, xh, yl, yh, n, m) in flat:
                new.append((xl*S, xh*S, yl*(S+LA), yh*(S+LA+1), n, m*p**A))
                for e in range(1, A):
                    Le = self.L(p**e)
                    new.append((xl*(S+Le), xh*(S+Le+1), yl*(S+Le), yh*(S+Le+1), n*p**e, m*p**e))
            flat = new
        # bring to common scale S^(k+1)
        flat = [(xl*S, xh*S, yl*tLo, yh*tHi, n, m) for (xl, xh, yl, yh, n, m) in flat]
        flat.sort()
        # sweep
        chains = 1
        first_xhi = flat[0][1]
        run_ylo = flat[0][2]      # max ylo in current chain
        run_yhi = flat[0][3]      # max yhi over everything so far
        min_gap = None; min_ov = None
        scale = S**(len(self.small)+1)
        starts = [flat[0][4]]
        for (xl, xh, yl, yh, n, m) in flat[1:]:
            if xh <= run_ylo and yl >= first_xhi:
                ov = run_ylo - xh
                if min_ov is None or ov < min_ov: min_ov = ov
                run_ylo = max(run_ylo, yl)
            elif xl > run_yhi:
                g = xl - run_yhi
                if min_gap is None or g < min_gap: min_gap = g
                chains += 1; first_xhi = xh; run_ylo = yl; starts.append(n)
            else:
                raise AssertionError(("undecided", n, m))
            run_yhi = max(run_yhi, yh)
        return dict(N=chains, flat=len(flat), tail=(tLo, tHi), nprimes=len(Q),
                    min_gap=min_gap/scale if min_gap else None, min_overlap=min_ov/scale if min_ov else None,
                    tail_width=(tHi-tLo)/S)

if __name__ == "__main__":
    small = [(2,5),(3,3),(5,2),(7,2),(11,2),(13,2),(17,2),(19,2)]
    for (a, b) in [(431,100), (108,25)]:
        for X in (1200, 2000):
            c = Cert(a, b, 10**30, small, X)
            res = c.run()
            print(f"r={a}/{b} X={X}:", res)
