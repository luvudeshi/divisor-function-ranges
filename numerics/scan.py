from explore import *
import sys
mp.dps = 30
lo, hi, step = float(sys.argv[1]), float(sys.argv[2]), float(sys.argv[3])
prev = None
r = lo
n = 0
while r <= hi + 1e-12:
    ivs, mighty = structure(r)
    cur = (len(ivs), tuple(mighty))
    if cur != prev:
        print(f"r={r:.5f}  N={len(ivs)}  mighty={mighty}", flush=True)
        prev = cur
    r += step
