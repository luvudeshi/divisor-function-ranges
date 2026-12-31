# Counterexamples to two monotonicity conjectures on ranges of divisor functions and examples of unitary Zubrilina numbers

Paper, Lean 4 formalization and numerical programs. The paper is at
[luvudeshi.me/papers/unitary-zubrilina-numbers.pdf](https://luvudeshi.me/papers/unitary-zubrilina-numbers.pdf)
and in this repository as [paper/main.pdf](paper/main.pdf).

For a real number `r > 1`, let `C_r` and `N*(-r)` be the numbers of connected components of the
closures of the ranges of the divisor function `σ_{-r}` and of the unitary divisor function
`σ*_{-r}`. The paper proves that

- `N*(-r) = C_r = 251, 253, 252, 251` at `r = 43/10, 431/100, 95/22, 108/25`, which disproves the
  monotonicity conjectures of Defant (arXiv:1507.02654, Conjecture 3.2) and of Achenjang and
  Berger (arXiv:1808.07550, Section 7);
- `N*(t)` is never equal to 4, to 6 or to 10, so that 4, 6 and 10 are unitary Zubrilina numbers;
  more precisely, `N*(-r) ≤ 3`, `= 5` or `≥ 7`, and `N*(-r) ≤ 9` or `≥ 11`, according to explicit
  inequalities between local factors, with `N*(-r) = 5` on `[7/3, 12/5]` and
  `N*(-r) ∈ {9, 11}` on `[5/2, 21/8]`;
- for large exponents: `N*(-r) ≥ ∏_{p ≤ Q} (1 + ⌊log_p Q⌋) ≥ 2^π(Q)` whenever `r ≥ Q + 1`
  (so `N*(-r) ≥ 2^π(r-1)` and `N*(-r) → ∞`), with an exact decomposition of the number of
  components behind it; an explicit upper bound, so that `N*(-r)` is finite for every `r > 1`;
  the function `r ↦ N*(-r)` is lower semicontinuous on `(1, ∞)` and has arbitrarily large
  upward jumps; and if its decreases are bounded, then there are infinitely many unitary Zubrilina
  numbers;
- for squarefree arguments: let `N_sf(t)` be the number of connected components of the closure of
  `{σ_t(n) : n squarefree}` (for squarefree `n`, `σ_t(n) = σ*_t(n) = ∏_{p | n} (1 + p^t)`). Then
  `N_sf(-r) = 2^π(Q) · N_sf,Q(-r)` whenever `r ≥ Q + 1`, where `N_sf,Q` is the same number for the
  squarefree integers all of whose prime factors exceed `Q`; `N_sf(-r) ≤ 2^π(P)` for `P ≥ 3042`
  with `4^r ≤ 2P`; consequently, for every `k`, only finitely many integers that are not divisible
  by `2^k` are values of `N_sf`, there are arbitrarily large odd integers that are not values, and
  the set of values of `N_sf` has natural density zero;
- for the infinitary divisor functions `σ^∞_t` of Cohen (the sum of `d^t` over the infinitary
  divisors `d` of `n`): every positive integer is, in exactly one way, a product of distinct
  integers of the form `p^(2^j)`, and `σ^∞_t(n)` is the product of the numbers `1 + q^t` over these
  factors `q` of `n`; all the statements of the previous item hold for the number `N^∞(t)` of
  connected components of the closure of the range of `σ^∞_t`, with the number of integers
  `p^(2^j) ≤ Q` in place of `π(Q)` and with the positive integers all of whose factors `p^(2^j)`
  exceed `Q` in place of the squarefree integers all of whose prime factors exceed `Q`. Both items
  are cases of one theorem on the products
  `∏_{q ∈ F} (1 + q^t)` over the finite subsets `F` of a set `Λ` of integers greater than 1 that
  contains all primes and whose finite subsets have pairwise different products.

Whether there are infinitely many unitary Zubrilina numbers (Defant's Conjecture 3.1) remains
open: the statement on bounded decreases is conditional, and the (non-rigorous) computations
reported in Section 11 of the paper suggest that the decreases of `N*(-r)` are not bounded. The
results for squarefree arguments and for the infinitary divisor functions show that the analogue
of the conjecture holds, with density one, in these two situations; the proof rests on a symmetry
that the unitary divisor function does not have (Remark 10.7 of the paper).

All theorems, corollaries and propositions of the paper are formalized in Lean 4 with Mathlib.

## Contents

| folder | contents |
|---|---|
| `paper/` | the paper: `main.tex`, `main.pdf` |
| `UnitaryRanges/` | the Lean formalization; its `README.md` lists the formal statements, relates them to the statements of the paper, and says what is not formalized |
| `numerics/` | Python programs (mpmath, sympy) for the numerical experiments, which are not rigorous; `gen_lean.py` and `gen_ten.py` generate the certificates and tables checked in Lean, and `refcheck.py` checks the certificates independently in exact integer arithmetic |

## Checking the formal proofs

```bash
cd UnitaryRanges
lake exe cache get   # download the precompiled Mathlib
lake build           # about ten minutes
lake env lean Audit.lean
```

The last command prints the axioms used by the main statements; each line should read
`depends on axioms: [propext, Classical.choice, Quot.sound]`.

## License

Copyright 2026 Luv Udeshi.

Everything in this repository except the paper is licensed under the Apache License, Version 2.0;
see [LICENSE](LICENSE). This covers in particular the Lean formalization in `UnitaryRanges/` and the
programs in `numerics/`. The paper (`paper/main.tex` and `paper/main.pdf`) is not covered by that
license: all rights to it are reserved by the author.
