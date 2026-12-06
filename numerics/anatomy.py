"""Numerical illustration (40-digit mpmath) of the gaps that open and close for 4.30 <= r <= 4.32 (unitary case)."""
from mpmath import mp, mpf, zeta, findroot
mp.dps = 40
def T19(r):
    v = zeta(r)/zeta(2*r)          # = prod over all primes of (1 + p^-r)
    for p in [2,3,5,7,11,13,17,19]: v /= (1 + mpf(p)**(-r))
    return v
def u(r, *ms):
    v = mpf(1)
    for m in ms: v *= (1 + mpf(m)**(-r))
    return v
close1 = lambda r: u(r,16,9,11,13) / (u(r,8,27,49,121,169)*T19(r)) - 1
close2 = lambda r: u(r,16,9,11,13) / (u(r,8,27,121,169)*T19(r)) - 1
open1  = lambda r: u(r,8) / (u(r,16,9,25,49,11,17,19)*T19(r)) - 1
open2  = lambda r: u(r,8) / (u(r,16,9,25,11,17,19)*T19(r)) - 1
if __name__ == "__main__":
    print("relative gaps beta/alpha - 1 (positive = gap present)")
    for name, r in [("43/10", mpf(43)/10), ("431/100", mpf(431)/100), ("95/22", mpf(95)/22), ("108/25", mpf(108)/25)]:
        print(f"r={name}: T19-1={float(T19(r)-1):.6e}  closing: {float(close1(r)):+.3e}, {float(close2(r)):+.3e};  opening: {float(open1(r)):+.3e}, {float(open2(r)):+.3e}")
    for nm, f, x0 in [("open2", open2, 4.3027), ("open1", open1, 4.3042), ("close1", close1, 4.3174), ("close2", close2, 4.3193)]:
        print(nm, "root:", findroot(f, x0))
