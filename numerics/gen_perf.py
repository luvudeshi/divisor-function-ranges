import refcheck as R
S = 10**20
def gen(kind, a, b, name):
    c = R.Ctx(a, b, S)
    tLo, tHi, Q = R.tail_bounds(c, kind, 19, 1200)
    small = R.primes_upto(19)
    res, _ = R.certify(kind, a, b, verbose=False)
    cuts = res['cuts']
    ols = [R.options(c, kind, p, A, tLo) for p, A in zip(small, cuts)]
    s = "[" + ",\n   ".join("[" + ", ".join("⟨%d, %d, %d, %d⟩" % o for o in os) + "]" for os in ols) + "]"
    return f"def {name} : List (List Bnd) :=\n  {s}\n\nexample : countB {S} {tLo} {tHi} {name} = some {res['N']} := by decide +kernel\n"
out = "import UnitaryRanges.Checker\nnamespace DivRanges\n\n" + gen('U', 431, 100, 'optsU431') + "\nend DivRanges\n"
open("../UnitaryRanges/PerfTest.lean", "w").write(out)
