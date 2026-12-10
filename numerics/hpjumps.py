"""Re-examine with 80 significant digits (mpmath, NOT rigorous) the changes of N*(-r) recorded in
the double-precision scans fine_unitary_1.95_4.31.txt and scan_3.2_4.6.txt.  Recorded changes
that are closer to each other than 2e-7 are grouped; around each group the events are located
again by bisection down to a resolution of 10^(-40), and the sequence of values found is compared
with the recorded one.

Usage:  python hpjumps.py [rmin] [rmax]
"""
import re
import sys
from collections import Counter
from mpmath import mp, mpf

from hpflat import refine, sig

mp.dps = 80


def read(fn):
    out = []
    for line in open(fn):
        m = re.match(r"r~([0-9.]+): N (\d+) -> (\d+)", line)
        if m:
            out.append((mpf(m.group(1)), int(m.group(2)), int(m.group(3))))
    return out


def recorded():
    """the changes of the fine scan, followed by those of the second scan beyond its range"""
    a = read("fine_unitary_1.95_4.31.txt")
    b = read("scan_3.2_4.6.txt")
    last = a[-1][0] + mpf(10) ** (-6)
    evs = a + [e for e in b if e[0] > last]
    assert all(evs[i][2] == evs[i + 1][1] for i in range(len(evs) - 1))
    return evs


if __name__ == "__main__":
    rmin = mpf(sys.argv[1]) if len(sys.argv) > 1 else mpf(1)
    rmax = mpf(sys.argv[2]) if len(sys.argv) > 2 else mpf(5)
    evs = recorded()
    vals = [evs[0][1]] + [e[2] for e in evs]
    print("recorded changes: %d; distinct values: %d; sizes: %s" % (
        len(evs), len(set(vals)), sorted(Counter(e[2] - e[1] for e in evs).items())), flush=True)
    w = mpf(10) ** (-7)
    groups = []
    for e in evs:
        if groups and e[0] - groups[-1][-1][0] < 2 * w:
            groups[-1].append(e)
        else:
            groups.append([e])
    differ = 0
    total = 0
    sizes = Counter()
    for gi, g in enumerate(groups):
        if not (rmin < g[0][0] <= rmax):
            continue
        lo, hi = g[0][0] - w, g[-1][0] + w
        if gi > 0:
            lo = max(lo, (groups[gi - 1][-1][0] + g[0][0]) / 2)
        if gi + 1 < len(groups):
            hi = min(hi, (groups[gi + 1][0][0] + g[-1][0]) / 2)
        slo, shi = sig(lo), sig(hi)
        out = []
        refine(lo, slo, hi, shi, out, mpf(10) ** (-40))
        # merge the signature changes found at the same place (within 1e-39) and drop those
        # that do not change the number of components
        found = []
        for (rr, x, y) in out:
            if len(x[0]) != len(y[0]):
                found.append((rr, len(x[0]), len(y[0])))
        rec = [(a, b) for (_, a, b) in g]
        hp = [(a, b) for (_, a, b) in found]
        same = rec == hp
        if not same:
            differ += 1
        total += len(hp)
        for (a, b) in hp:
            sizes[b - a] += 1
        print("r ~ %s: recorded %s; with 80 digits: %s%s" % (
            mp.nstr(g[0][0], 10), " ".join("%d->%d" % x for x in rec),
            ", ".join("%s: %d->%d" % (mp.nstr(rr, 16), a, b) for (rr, a, b) in found),
            "" if same else "   <<< DIFFERS"), flush=True)
    print("groups examined: %d; events found with 80 digits: %d; sizes: %s; groups that differ "
          "from the record: %d" % (len(groups), total, sorted(sizes.items()), differ))
