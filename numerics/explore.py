"""Exploration: structure of the closure of the range of the unitary divisor function sigma*_{-r}.

We work in log-coordinates: L_r = log(closure of sigma*_{-r}(N)).
t(q) = log(1+q^{-r}); for each prime p the admissible contributions are 0 or t(p^a), a>=1.
"""
from mpmath import mp, mpf, log, zeta, primepi
import sys
mp.dps = 40

def primes_upto(n):
    s = bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**0.5)+1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]

PR = primes_upto(20000)

def t(q, r):
    return log(1 + mpf(q)**(-r))

def structure(r, verbose=False, maxa=400):
    """Return list of intervals (in log scale) of L_r, plus info."""
    r = mpf(r)
    Tall = log(zeta(r)) - log(zeta(2*r))
    # tails T_p = sum_{q>p} t(q)
    tails = {}
    acc = Tall
    mighty = []
    for p in PR:
        acc -= t(p, r)
        tails[p] = acc
        if t(p, r) - t(p*p, r) > acc:
            mighty.append(p)
    if not mighty:
        return [(mpf(0), Tall)], mighty
    P = mighty[-1]
    # base: all primes > P fill the interval [0, T_P]
    ivs = [(mpf(0), tails[P])]
    for p in reversed([q for q in PR if q <= P]):
        s = [t(p**a, r) for a in range(1, maxa)]
        new = []
        for (a_, b_) in ivs:
            ln = b_ - a_
            # find least index i (0-based -> exponent i+1) with s[i]-s[i+1] <= ln
            i = 0
            while s[i] - s[i+1] > ln:
                i += 1
                if i >= maxa-2: raise RuntimeError("maxa too small")
            # exponents 1..i separate copies, exponents >= i+1 merge with base copy
            new.append((a_, s[i] + b_))
            for k in range(i):
                new.append((s[k] + a_, s[k] + b_))
        new.sort()
        merged = [list(new[0])]
        for (a_, b_) in new[1:]:
            if a_ <= merged[-1][1]:
                if b_ > merged[-1][1]: merged[-1][1] = b_
            else:
                merged.append([a_, b_])
        ivs = [tuple(x) for x in merged]
        if verbose:
            print("after prime", p, "components:", len(ivs))
    return ivs, mighty

if __name__ == "__main__":
    for r in [1.5, 1.97, 1.98, 2, 2.1, 2.2, 2.3, 2.5, 2.75, 3, 3.5, 4]:
        ivs, mighty = structure(r)
        print(r, len(ivs), mighty)
