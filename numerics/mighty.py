from mpmath import mp, mpf, zeta, findroot, log
mp.dps = 50
def primes_upto(n):
    s = bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**0.5)+1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]
PR = primes_upto(50)
def F(p):
    # (1+p^-r) = (1+p^-2r) * T_p(r),  T_p = prod_{q>p}(1+q^-r)
    def f(r):
        T = zeta(r)/zeta(2*r)
        for q in PR:
            if q <= p: T /= (1+mpf(q)**(-r))
        return log(1+mpf(p)**(-r)) - log(1+mpf(p)**(-2*r)) - log(T)
    return f
for p, guess in [(3, 1.97), (2, 2.16), (5, 2.31), (7, 2.43), (13, 3.51), (11, 3.77)]:
    print(p, mp.nstr(findroot(F(p), guess), 40))
