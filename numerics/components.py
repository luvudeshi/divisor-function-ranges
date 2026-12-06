"""Exact-arithmetic component lists with labels (unitary case), to describe which gaps open/close."""
import refcheck as R
from sympy import factorint
S = 10**20
def comps(a, b, kind='U'):
    c = R.Ctx(a, b, S)
    tLo, tHi, Q = R.tail_bounds(c, kind, 19, 1200)
    small = R.primes_upto(19)
    res, _ = R.certify(kind, a, b, verbose=False)
    cuts = res['cuts']
    items = [((1, 1, 1, 1), ())]
    for p, A in reversed(list(zip(small, cuts))):
        os = R.options(c, kind, p, A, tLo)
        if kind == 'U':
            labs = [('*', A)] + [(e, e) for e in range(1, A)]      # (choice, exponent used for right label)
        else:
            labs = [(e, e) for e in range(A)] + [('*', A)]
        new = []
        for (b4, lab) in items:
            for o, l in zip(os, labs):
                new.append(((o[0]*b4[0], o[1]*b4[1], o[2]*b4[2], o[3]*b4[3]), ((p, l[0]),) + lab))
        items = new
    sc = [((xl*S, xh*S, yl*tLo, yh*tHi), lab) for ((xl, xh, yl, yh), lab) in items]
    sc.sort()
    chains = [[sc[0]]]
    sep = 0; fx = sc[0][0][1]; ry = sc[0][0][2]; ryh = sc[0][0][3]
    for it in sc[1:]:
        (xl, xh, yl, yh), lab = it
        if sep < xl and xh <= ry and fx <= yl:
            ry = max(ry, yl); ryh = max(ryh, yh); chains[-1].append(it)
        elif ryh < xl:
            sep = ryh; fx = xh; ry = yl; ryh = max(ryh, yh); chains.append([it])
        else:
            raise AssertionError
    return chains, cuts, S**9

def lab_left(lab, cuts):   # integer n with sigma*(n) = left endpoint (unitary)
    n = 1
    for (p, ch) in lab:
        if ch != '*': n *= p**ch
    return n
def lab_right(lab, cuts, small=R.primes_upto(19)):
    n = 1
    A = dict(zip(small, cuts))
    for (p, ch) in lab:
        n *= p**(A[p] if ch == '*' else ch)
    return n

if __name__ == "__main__":
    out = {}
    for (a, b) in [(43, 10), (431, 100), (95, 22), (108, 25)]:
        chains, cuts, sc = comps(a, b)
        part = []
        for ch in chains:
            first = min(ch, key=lambda it: it[0][0]); last = max(ch, key=lambda it: it[0][2])
            part.append((frozenset(l for _, l in ch), lab_left(first[1], cuts), lab_right(last[1], cuts), first[0][0]/sc, last[0][3]/sc))
        out[(a, b)] = part
        print(f"r={a}/{b}: {len(part)} components")
    def fs(n): return "*".join(f"{p}^{e}" if e > 1 else str(p) for p, e in sorted(factorint(n).items()))
    A, B, C, D = out[(43,10)], out[(431,100)], out[(95,22)], out[(108,25)]
    print("partition at 43/10 == partition at 108/25:", [x[0] for x in A] == [x[0] for x in D])
    def diff(P, Q, nameP, nameQ):
        setsQ = set(x[0] for x in Q)
        for i, x in enumerate(P):
            if x[0] not in setsQ:
                print(f"  component #{i+1} of {nameP} (not a component of {nameQ}): left n = {x[1]} = {fs(x[1])}, right m = {x[2]} = {fs(x[2])}, [{x[3]:.12f}, {x[4]:.12f}]")
    print("components at 431/100 not present at 43/10:"); diff(B, A, "431/100", "43/10")
    print("components at 43/10 not present at 431/100:"); diff(A, B, "43/10", "431/100")
    print("components at 95/22 not present at 431/100:"); diff(C, B, "95/22", "431/100")
    print("components at 108/25 not present at 95/22:"); diff(D, C, "108/25", "95/22")
