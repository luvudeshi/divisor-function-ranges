"""Flat description of L_r = log closure of range of sigma*_{-r}.

L_r = union over 'choices' c of intervals
   [ sum_{p: c_p != *} t(p^{c_p}),  same + sum_{p: c_p = *} t(p^{A_p}) + T_P ]
where P = largest mighty* prime, primes p <= P, A_p = least a>=1 with t(p^a)-t(p^{a+1}) <= T_P,
c_p in {1..A_p-1} or '*'.
Left label  = n  = prod p^{c_p}           (value u(n))
Right label = m  = prod_{c_p != *} p^{c_p} * prod_{c_p = *} p^{A_p}  (value u(m) * tail_P)
"""
from mpmath import mp, mpf, log, zeta
import itertools, sys
mp.dps = 30

def primes_upto(n):
    s = bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**0.5)+1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]
PR = primes_upto(3000)

def t(q, r):
    return log(1 + mpf(q)**(-r))

def setup(r):
    r = mpf(r)
    Tall = log(zeta(r)) - log(zeta(2*r))
    acc = Tall
    tails = {}
    mighty = []
    for p in PR:
        acc -= t(p, r)
        tails[p] = acc
        if t(p, r) - t(p*p, r) > acc:
            mighty.append(p)
    return r, Tall, tails, mighty

def flat(r):
    r, Tall, tails, mighty = setup(r)
    if not mighty:
        return [(mpf(0), Tall, 1, 1)], mighty, 1, Tall
    P = mighty[-1]
    TP = tails[P]
    ps = [q for q in PR if q <= P]
    opts = []
    for p in ps:
        a = 1
        while t(p**a, r) - t(p**(a+1), r) > TP:
            a += 1
        A = a
        o = [(mpf(0), t(p**A, r), 1, p**A)]   # '*': left add 0, right add t(p^A)
        for c in range(1, A):
            v = t(p**c, r)
            o.append((v, v, p**c, p**c))
        opts.append(o)
    ivs = []
    for combo in itertools.product(*opts):
        x = sum(c[0] for c in combo); y = sum(c[1] for c in combo) + TP
        n = 1; m = 1
        for c in combo:
            n *= c[2]; m *= c[3]
        ivs.append((x, y, n, m))
    ivs.sort()
    return ivs, mighty, P, TP

def components(ivs):
    comps = []
    minslack = None
    cur = list(ivs[0])
    for (x, y, n, m) in ivs[1:]:
        if x <= cur[1]:
            sl = cur[1] - x
            if minslack is None or sl < minslack[0]: minslack = (sl, n, cur[3])
            if y > cur[1]:
                cur[1] = y; cur[3] = m
        else:
            comps.append(tuple(cur))
            cur = [x, y, n, m]
    comps.append(tuple(cur))
    return comps, minslack

def describe(r):
    ivs, mighty, P, TP = flat(r)
    comps, minslack = components(ivs)
    print(f"r={r}: N={len(comps)}, mighty={mighty}, #flat={len(ivs)}")
    for i, (x, y, n, m) in enumerate(comps):
        gap = f"  gap_after={float(comps[i+1][0]-y):.3e}" if i+1 < len(comps) else ""
        print(f"   [u({n}), u({m})*tail_{P}]  = [{float(mp.exp(x)):.6f}, {float(mp.exp(y)):.6f}]{gap}")
    if minslack: print("   min slack", float(minslack[0]), "between left", minslack[1], "and right", minslack[2])

if __name__ == "__main__":
    for r in sys.argv[1:]:
        describe(float(r))
