# UnitaryRanges

Lean 4 / Mathlib formalization accompanying the paper
*Counterexamples to two monotonicity conjectures on ranges of divisor functions and examples of unitary Zubrilina numbers*
(`../paper/main.pdf`).

## What is proved

Let `σ*_t` be the unitary divisor function and `σ_t` the ordinary divisor function with a real
exponent `t`, let `N*(t)` be the number of connected components of the closure of `σ*_t(ℕ)`, and
let `C_r` be the number of connected components of the closure of `σ_{-r}(ℕ)`.

### Non-monotonicity (`UnitaryRanges/Main.lean`)

| Lean name | statement |
|---|---|
| `Nstar_43_10`, `Nstar_431_100`, `Nstar_95_22`, `Nstar_108_25` | `N*(-43/10) = 251`, `N*(-431/100) = 253`, `N*(-95/22) = 252`, `N*(-108/25) = 251` |
| `Nstar_not_monotone` | `r ↦ N*(-r)` is not monotonically increasing on `(1, ∞)` (Defant's Conjecture 3.2, arXiv:1507.02654, is false) |
| `Nstar_levelSet_not_ordConnected` | `{t : N*(t) = 251}` is not an interval |
| `Cnum_43_10`, `Cnum_431_100`, `Cnum_95_22`, `Cnum_108_25` | `C_{43/10} = 251`, `C_{431/100} = 253`, `C_{95/22} = 252`, `C_{108/25} = 251` |
| `Cnum_not_monotone` | `r ↦ C_r` is neither nondecreasing nor nonincreasing on `(1, ∞)` (the monotonicity conjecture of Achenjang and Berger is false) |
| `Cnum_levelSet_Ioi_not_ordConnected`, `Cnum_levelSet_not_ordConnected` | neither `{r > 1 : C_r = 251}` nor `{r : C_r = 251}` is an interval |

### The numbers 4 and 6 are unitary Zubrilina numbers (`UnitaryRanges/ZubMain.lean`, `UnitaryRanges/ZubSixMain.lean`)

For `r > 1` and a prime `p` let `T_p = tail (unitarySigma (-r)) p` be the supremum of `σ*_{-r}`
over the integers all of whose prime factors exceed `p`, and say that `p` is *mighty* for `r` if
`(1 + p^(-2r)) T_p < 1 + p^(-r)` (`Mighty p r`).

| Lean name | statement |
|---|---|
| `Nstar_ne_four`, `Nstar_ne_six`, `Nstar_ne_four_and_ne_six` | `N*(t) ≠ 4` and `N*(t) ≠ 6` for every real `t` |
| `Nstar_le_three` | if `r > 1` and 5 is not mighty, then `N*(-r) ≤ 3` |
| `Nstar_eq_five` | if `r > 1`, 5 is mighty and 7 is not mighty, then `N*(-r) = 5` |
| `seven_le_Nstar` | if `r > 1` and 7 is mighty, then `N*(-r) ≥ 7` |
| `not_mighty_five`, `mighty_five` | 5 is not mighty for `1 < r ≤ 11/5` and mighty for `r ≥ 7/3` |
| `not_mighty_seven`, `mighty_seven` | 7 is not mighty for `1 < r ≤ 12/5` and mighty for `r ≥ 49/20` |
| `Nstar_eq_five_of_mem_Icc` | `N*(-r) = 5` for `7/3 ≤ r ≤ 12/5` |
| `Nstar_eq_top_of_nonneg`, `Nstar_eq_one` | `N*(t) = ∞` for `t ≥ 0`, and `N*(t) = 1` for `-1 ≤ t < 0` |

### The number 10 is a unitary Zubrilina number (`UnitaryRanges/ZubTenMain.lean`)

Say that 5 is *strongly mighty* for `r` if `(1 + 9^(-r)) (1 + 25^(-r)) T_5 < 1 + 5^(-r)`
(`StronglyMighty r`).

| Lean name | statement |
|---|---|
| `Nstar_ne_ten`, `Nstar_ne_four_six_ten` | `N*(t) ≠ 10` for every real `t`; together with the above, `N*(t) ∉ {4, 6, 10}` |
| `Nstar_le_nine` | if `r > 1` and 5 is not strongly mighty, then `N*(-r) ≤ 9` |
| `eleven_le_Nstar` | if `r > 1` and 5 is strongly mighty, then `N*(-r) ≥ 11` |
| `not_stronglyMighty`, `stronglyMighty` | 5 is not strongly mighty for `1 < r ≤ 5/2` and strongly mighty for `r ≥ 21/8` |
| `nine_le_Nstar`, `Nstar_le_eleven` | `N*(-r) ≥ 9` for `r ≥ 5/2`, and `N*(-r) ≤ 11` for `5/2 ≤ r ≤ 21/8` |
| `Nstar_eq_nine_or_eleven` | `N*(-r) ∈ {9, 11}` for `5/2 ≤ r ≤ 21/8` |
| `Nstar_eq_nine`, `Nstar_eq_eleven` | `N*(-r) = 9` if `r ≥ 5/2` and 5 is not strongly mighty; `N*(-r) = 11` if `1 < r ≤ 21/8` and 5 is strongly mighty |
| `Nstar_five_halves`, `Nstar_twentyone_eighths` | `N*(-5/2) = 9` and `N*(-21/8) = 11` |

### Large exponents (`UnitaryRanges/LargeLower.lean`, `LargeSemicont.lean`, `LargeUpper.lean`, `LargeJumps.lean`)

For a natural number `n` let `udiv n` be the set of unitary divisors of `n` and
`udivLe Q n` the set of those that are at most `Q`.

| Lean name | statement |
|---|---|
| `usig_numComponents_eq_sum` | if `r > 1`, `r ≥ Q + 1` and `C ⊆ ℕ`, then the number of components of the closure of `σ*_{-r}(C)` is the sum, over the sets `a ⊆ {0, …, Q}`, of the numbers of components of the closures of `σ*_{-r}({n ∈ C : udivLe Q n = a})` |
| `card_divisors_lcmUpto_le_Nstar`, `card_divisors_lcmUpto`, `two_pow_primeCounting_le_card` | if `r > 1` and `r ≥ Q + 1`, then `N*(-r)` is at least the number of divisors of `lcm(1, …, Q)`, which is `∏_{p ≤ Q} (1 + ⌊log_p Q⌋) ≥ 2^π(Q)` |
| `two_pow_primeCounting_le_Nstar`, `le_Nstar_of_two_pow` | `N*(-r) ≥ 2^π(Q)` for `r ≥ Q + 1`, and `N*(-r) ≥ Q` for `r ≥ 2^Q + 1` |
| `sqrt_lt_card_primes` | for `n ≥ 3042` the interval `(n, 2n]` contains more than `√(2n)` primes |
| `Nstar_le_prod_clog`, `Nstar_lt_top` | if `r > 1`, `P ≥ 3042`, `4^r ≤ 2P` and `P' > P` is prime, then `N*(-r) ≤ ∏_{p ≤ P} ⌈log_p P'⌉`; hence `N*(-r) < ∞` for every `r > 1` |
| `usig_numComponents_lsc`, `Nstar_lsc`, `Nstar_lowerSemicontinuous` | lower semicontinuity in `r` of the number of components of the closure of `σ*_{-r}(C)`, for every `C ⊆ ℕ`; in particular `r ↦ N*(-r)` is lower semicontinuous on `(1, ∞)` |
| `Nstar_jump` | for every `J ≥ 1` there is `r₀ ≥ 2^J + 1` such that every interval `(r₀, r₀ + ε)` contains an `r` with `N*(-r) ≥ N*(-r₀) + J` |
| `infinite_zubrilina_of_bounded_decrease` | if `N*(-r) ≤ N*(-s) + C` for all `1 < r < s`, then for every `M` there is `m ≥ M` with `N*(t) ≠ m` for all real `t` |
| `infinite_zubrilina_or_unbounded_decrease` | there are infinitely many unitary Zubrilina numbers, or for every `C` there are `1 < r < s` with `N*(-r) > N*(-s) + C` |

The infinitude of unitary Zubrilina numbers itself (Defant's Conjecture 3.1) is not proved.

### Squarefree arguments (`UnitaryRanges/LargeSquarefree.lean`)

For a squarefree `n` every divisor of `n` is unitary, so that
`σ_t(n) = σ*_t(n) = ∏_{p ∣ n} (1 + p^t)`.  Let `Nsqf t` be the number of connected components of
the closure of `σ*_t({n : n squarefree})`, and let `NsqfCore Q t` be the same number for the
squarefree integers all of whose prime factors are greater than `Q` (`sqfCore Q`).

| Lean name | statement |
|---|---|
| `Nsqf_eq_one`, `Nsqf_eq_top` | `Nsqf t = 1` for `-1 ≤ t < 0`, and `Nsqf t = ∞` for `t ≥ 0` |
| `Nsqf_eq_two_pow_mul` | if `r > 1` and `r ≥ Q + 1`, then `Nsqf (-r) = 2^π(Q) * NsqfCore Q (-r)` |
| `two_pow_primeCounting_dvd`, `two_pow_primeCounting_le_Nsqf` | if `r > 1` and `r ≥ Q + 1`, then `2^π(Q)` divides `Nsqf (-r)`, and `Nsqf (-r) ≥ 2^π(Q)` |
| `Nsqf_le_two_pow`, `Nsqf_lt_top` | if `r > 1`, `P ≥ 3042` and `4^r ≤ 2P`, then `Nsqf (-r) ≤ 2^π(P)`; hence `Nsqf (-r) < ∞` for every `r > 1` |
| `Nsqf_value_le_of_not_dvd` | if `Nsqf t = m` for a real `t` and a natural number `m` that is not divisible by `2^π(Q)`, then `m ≤ 2^π(max 3042 (4^(Q+1)))` |
| `finite_Nsqf_values_not_dvd` | for every `k`, the set of the natural numbers `m` that are not divisible by `2^k` and satisfy `Nsqf t = m` for some real `t` is finite |
| `exists_odd_not_Nsqf_value` | for every `M` there is an odd `m ≥ M` with `Nsqf t ≠ m` for all real `t` |
| `Nsqf_values_density_zero` | `#{m < x : Nsqf t = m for some real t} / x → 0` as `x → ∞` |
| `two_dvd_Nsqf`, `four_dvd_Nsqf` | if `Nsqf (-r) = m` for a natural number `m`, then `m` is even if `r ≥ 3`, and divisible by `4` if `r ≥ 4` |

### Sets with distinct subset products (`UnitaryRanges/LargeBinary.lean`)

Let `Λ` be a set of natural numbers.  For a finite set `F` let `binVal t F = ∏_{q ∈ F} (1 + q^t)`,
let `binRange Λ t` be the set of the numbers `binVal t F` for the finite subsets `F` of `Λ`, and
let `Nbin Λ t` be the number of connected components of its closure.  `ProdInj Λ` says that
different finite subsets of `Λ` have different products, `binCount Λ Q` is the number of elements
of `Λ` that are at most `Q`, and `binAbove Λ Q` is the set of the elements of `Λ` that are greater
than `Q`.  In the following table `hΛ` stands for the two hypotheses `ProdInj Λ` and
`∀ q ∈ Λ, 0 < q`, and `hprimes` for the hypothesis that `Λ` contains all primes.

| Lean name | statement |
|---|---|
| `Nbin_eq_one`, `Nbin_eq_top` | under `hprimes`: `Nbin Λ t = 1` for `-1 ≤ t < 0`, and `Nbin Λ t = ∞` for `t ≥ 0` |
| `Nbin_eq_two_pow_mul` | under `hΛ`: if `r > 1` and `r ≥ Q + 1`, then `Nbin Λ (-r) = 2^(binCount Λ Q) * Nbin (binAbove Λ Q) (-r)` |
| `two_pow_binCount_dvd`, `two_pow_binCount_le_Nbin` | under `hΛ`: if `r > 1` and `r ≥ Q + 1`, then `2^(binCount Λ Q)` divides `Nbin Λ (-r)` (if this is a natural number), and `Nbin Λ (-r) ≥ 2^(binCount Λ Q)` |
| `Nbin_le_two_pow`, `Nbin_lt_top` | under `hprimes`: if `r > 1`, `P ≥ 3042` and `4^r ≤ 2P`, then `Nbin Λ (-r) ≤ 2^(binCount Λ P)`; hence `Nbin Λ (-r) < ∞` for every `r > 1` |
| `Nbin_value_le_of_not_dvd` | under `hΛ` and `hprimes`: if `Nbin Λ t = m` for a real `t` and a natural number `m` that is not divisible by `2^(binCount Λ Q)`, then `m ≤ 2^(binCount Λ (max 3042 (4^(Q+1))))` |
| `finite_Nbin_values_not_dvd`, `exists_odd_not_Nbin_value`, `Nbin_values_density_zero` | under `hΛ` and `hprimes`: for every `k`, only finitely many natural numbers that are not divisible by `2^k` are values of `Nbin Λ`; for every `M` there is an odd `m ≥ M` with `Nbin Λ t ≠ m` for all real `t`; and `#{m < x : Nbin Λ t = m for some real t} / x → 0` as `x → ∞` |
| `prodInj_primes`, `Nbin_primes`, `Nbin_primes_above`, `binCount_primes` | the set of all primes satisfies `ProdInj`, and for this set `Nbin`, `Nbin` of the primes greater than `Q`, and `binCount` are `Nsqf`, `NsqfCore Q` and `Nat.primeCounting` (`prodInj_primes` is in `LargeInfinitary.lean`) |

### The infinitary divisor functions (`UnitaryRanges/LargeInfinitary.lean`)

`IsInfDivisor d n` says that `d` divides `n` and that, for every prime `p`, every binary digit 1
of the exponent of `p` in `d` is a binary digit 1 of the exponent of `p` in `n`, and
`infSigma t n` is the sum of `d^t` over the infinitary divisors `d` of `n`.  `infPrimes` is the
set of the integers `p^(2^j)` with `p` prime, and `infFactors n` is the set of the numbers
`p^(2^j)` such that `2^j` occurs in the binary expansion of the exponent of `p` in `n`.  `Ninf t`
is the number of connected components of the closure of the range of `infSigma t` on the positive
integers, `NinfCore Q t` is the same number for the positive integers `n` such that all elements
of `infFactors n` are greater than `Q` (`infCore Q`), and `infCount Q` is the number of elements
of `infPrimes` that are at most `Q`.

| Lean name | statement |
|---|---|
| `prod_infFactors`, `infFactors_prod`, `prodInj_infPrimes` | every `n ≠ 0` is the product of the elements of `infFactors n`; `infFactors (∏ F) = F` for every finite subset `F` of `infPrimes`; hence different finite subsets of `infPrimes` have different products |
| `infDivisors_eq_subProds`, `isInfDivisor_iff_infFactors_subset` | for `n ≠ 0`, the infinitary divisors of `n` are the products of the subsets of `infFactors n`, and `d` is an infinitary divisor of `n` if and only if `d ∣ n` and `infFactors d ⊆ infFactors n` |
| `infSigma_eq_prod` | for `n ≠ 0`, `infSigma t n = ∏_{q ∈ infFactors n} (1 + q^t)` |
| `isInfDivisor_prime_pow_iff` | for a prime `p`, `p^c` is an infinitary divisor of `p^a` if and only if every binary digit 1 of `c` is a binary digit 1 of `a` |
| `Ninf_eq_one`, `Ninf_eq_top` | `Ninf t = 1` for `-1 ≤ t < 0`, and `Ninf t = ∞` for `t ≥ 0` |
| `Ninf_eq_two_pow_mul` | if `r > 1` and `r ≥ Q + 1`, then `Ninf (-r) = 2^(infCount Q) * NinfCore Q (-r)` |
| `two_pow_infCount_dvd`, `two_pow_infCount_le_Ninf` | if `r > 1` and `r ≥ Q + 1`, then `2^(infCount Q)` divides `Ninf (-r)`, and `Ninf (-r) ≥ 2^(infCount Q)` |
| `Ninf_le_two_pow`, `Ninf_lt_top` | if `r > 1`, `P ≥ 3042` and `4^r ≤ 2P`, then `Ninf (-r) ≤ 2^(infCount P)`; hence `Ninf (-r) < ∞` for every `r > 1` |
| `Ninf_value_le_of_not_dvd` | if `Ninf t = m` for a real `t` and a natural number `m` that is not divisible by `2^(infCount Q)`, then `m ≤ 2^(infCount (max 3042 (4^(Q+1))))` |
| `finite_Ninf_values_not_dvd`, `exists_odd_not_Ninf_value`, `Ninf_values_density_zero` | for every `k`, only finitely many natural numbers that are not divisible by `2^k` are values of `Ninf`; for every `M` there is an odd `m ≥ M` with `Ninf t ≠ m` for all real `t`; and `#{m < x : Ninf t = m for some real t} / x → 0` as `x → ∞` |
| `primeCounting_le_infCount`, `infCount_eq_ncard` | `π(Q) ≤ infCount Q`, and `infCount Q` is the number of the `q ∈ infPrimes` with `q ≤ Q` |
| `mem_infPrimes_of_le_four`, `infCount_of_le_four` | a natural number `q ≤ 4` belongs to `infPrimes` if and only if `q ≥ 2`; hence `infCount Q = Q - 1` for `Q ≤ 4` |
| `two_dvd_Ninf`, `four_dvd_Ninf`, `eight_dvd_Ninf` | if `Ninf (-r) = m` for a natural number `m`, then `m` is even if `r ≥ 3`, divisible by `4` if `r ≥ 4`, and divisible by `8` if `r ≥ 5` |

### Definitions

The statements above rest on the following definitions (`UnitaryRanges/Defs.lean`,
`UnitaryRanges/Main.lean`, `UnitaryRanges/ZubSixMain.lean`, `UnitaryRanges/ZubTenMain.lean`,
`UnitaryRanges/LargeLower.lean`, `UnitaryRanges/LargeSquarefree.lean`,
`UnitaryRanges/LargeBinary.lean`, `UnitaryRanges/LargeInfinitary.lean`).

```lean
noncomputable def unitarySigma (t : ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d)), (d : ℝ) ^ t
noncomputable def sigmaR (t : ℝ) (n : ℕ) : ℝ := ∑ d ∈ n.divisors, (d : ℝ) ^ t
def posRange (f : ℕ → ℝ) : Set ℝ := f '' {n | 0 < n}
noncomputable def numComponents (K : Set ℝ) : ℕ∞ := ENat.card (ConnectedComponents K)
noncomputable def Nstar (t : ℝ) : ℕ∞ := numComponents (closure (posRange (unitarySigma t)))
noncomputable def Cnum (r : ℝ) : ℕ∞ := numComponents (closure (posRange (sigmaR (-r))))

def Rough (k n : ℕ) : Prop := 0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → k < p
noncomputable def tail (f : ℕ → ℝ) (k : ℕ) : ℝ := sSup (f '' {n | Rough k n})
def Mighty (p : ℕ) (r : ℝ) : Prop :=
  (1 + ((p : ℝ) ^ (-r)) ^ 2) * tail (unitarySigma (-r)) p < 1 + (p : ℝ) ^ (-r)
def StronglyMighty (r : ℝ) : Prop :=
  (1 + ((3 : ℝ) ^ (-r)) ^ 2) * (1 + ((5 : ℝ) ^ (-r)) ^ 2) * tail (unitarySigma (-r)) 5 <
    1 + (5 : ℝ) ^ (-r)

def udiv (n : ℕ) : Finset ℕ := n.divisors.filter (fun d => Nat.Coprime d (n / d))
def udivLe (Q n : ℕ) : Finset ℕ := (udiv n).filter (fun d => d ≤ Q)

def sqfCore (Q : ℕ) : Set ℕ := {m | Squarefree m ∧ ∀ p : ℕ, p.Prime → p ∣ m → Q < p}
noncomputable def Nsqf (t : ℝ) : ℕ∞ :=
  numComponents (closure (unitarySigma t '' {n : ℕ | Squarefree n}))
noncomputable def NsqfCore (Q : ℕ) (t : ℝ) : ℕ∞ :=
  numComponents (closure (unitarySigma t '' sqfCore Q))
def primesDvdLe (Q n : ℕ) : Finset ℕ := n.primeFactors.filter (fun p => p ≤ Q)
def sqfLe (Q : ℕ) (T : Finset ℕ) : Finset ℕ := (∏ p ∈ T, p).divisors.filter (fun d => d ≤ Q)
noncomputable def sqfSigma (t : ℝ) (n : ℕ) : ℝ := ∏ p ∈ n.primeFactors, (1 + (p : ℝ) ^ t)

noncomputable def binVal (t : ℝ) (F : Finset ℕ) : ℝ := ∏ q ∈ F, (1 + (q : ℝ) ^ t)
noncomputable def binRange (Λ : Set ℕ) (t : ℝ) : Set ℝ :=
  binVal t '' {F : Finset ℕ | ∀ q ∈ F, q ∈ Λ}
noncomputable def Nbin (Λ : Set ℕ) (t : ℝ) : ℕ∞ := numComponents (closure (binRange Λ t))
def ProdInj (Λ : Set ℕ) : Prop :=
  ∀ F G : Finset ℕ, (∀ q ∈ F, q ∈ Λ) → (∀ q ∈ G, q ∈ Λ) → ∏ q ∈ F, q = ∏ q ∈ G, q → F = G
def binAbove (Λ : Set ℕ) (Q : ℕ) : Set ℕ := {q | q ∈ Λ ∧ Q < q}
noncomputable def binLe (Λ : Set ℕ) (Q : ℕ) : Finset ℕ := (Finset.range (Q + 1)).filter (· ∈ Λ)
noncomputable def binCount (Λ : Set ℕ) (Q : ℕ) : ℕ := (binLe Λ Q).card
def subProds (F : Finset ℕ) : Finset ℕ := F.powerset.image fun B => ∏ q ∈ B, q

def infPrimes : Set ℕ := {q | ∃ p j : ℕ, p.Prime ∧ q = p ^ 2 ^ j}
def infFactors (n : ℕ) : Finset ℕ :=
  n.primeFactors.biUnion fun p =>
    (n.factorization p).bitIndices.toFinset.image fun j => p ^ 2 ^ j
def IsInfDivisor (d n : ℕ) : Prop :=
  d ∣ n ∧ ∀ p j : ℕ, (d.factorization p).testBit j = true → (n.factorization p).testBit j = true
noncomputable def infDivisors (n : ℕ) : Finset ℕ := n.divisors.filter fun d => IsInfDivisor d n
noncomputable def infSigma (t : ℝ) (n : ℕ) : ℝ := ∑ d ∈ infDivisors n, (d : ℝ) ^ t
noncomputable def Ninf (t : ℝ) : ℕ∞ := numComponents (closure (posRange (infSigma t)))
noncomputable def infCount (Q : ℕ) : ℕ := binCount infPrimes Q
def infCore (Q : ℕ) : Set ℕ := {n | 0 < n ∧ ∀ q ∈ infFactors n, Q < q}
noncomputable def NinfCore (Q : ℕ) (t : ℝ) : ℕ∞ :=
  numComponents (closure (infSigma t '' infCore Q))
```

A set of real numbers is an interval if and only if it is order connected (`Set.OrdConnected`).

## Correspondence with the paper

| paper | Lean | file |
|---|---|---|
| Theorem 1.3 | `Nstar_43_10`, `Nstar_431_100`, `Nstar_95_22`, `Nstar_108_25`, `Cnum_43_10`, `Cnum_431_100`, `Cnum_95_22`, `Cnum_108_25` | `Main.lean` |
| Corollary 1.4 | `Nstar_not_monotone`, `Cnum_not_monotone`, `Nstar_levelSet_not_ordConnected`, `Cnum_levelSet_Ioi_not_ordConnected` | `Main.lean` |
| Theorem 1.5 | `Nstar_ne_four_six_ten` | `ZubTenMain.lean` |
| Theorem 1.6 | (a) `Nstar_le_three`, (b) `Nstar_eq_five`, (c) `seven_le_Nstar`; the thresholds are `not_mighty_five`, `mighty_five`, `not_mighty_seven`, `mighty_seven`; the last assertion is `Nstar_eq_five_of_mem_Icc` | `ZubSixMain.lean` |
| Theorem 1.7 | (a) `Nstar_le_nine`, (b) `eleven_le_Nstar`; the thresholds are `not_stronglyMighty`, `stronglyMighty`; the last two assertions are `Nstar_eq_nine_or_eleven`, `Nstar_five_halves`, `Nstar_twentyone_eighths` | `ZubTenMain.lean` |
| the numbers `T_k` of Section 2 | `tail` | `Defs.lean` |
| Lemma 2.1 | `tail_pred_eq`, `tail_pred_le` | `Tail.lean` |
| Definition 2.2 | `OptsValid` | `Defs.lean` |
| Theorem 2.3 | `closure_posRange_eq`; hypothesis (B) is `LargeOK`, hypothesis (C) is the argument `hsmall` | `Structure.lean` |
| Lemmas 2.4, 2.5, 2.6 | `structure_rough_dense`, `structure_fill`, `structure_cover` | `Structure.lean` |
| Lemma 3.1 | `uOpts_valid` | `Unitary.lean` |
| Lemma 3.2 | `oOpts_valid` | `Ordinary.lean` |
| Lemma 3.3 | for `σ*_{-r}`: `usig_largeOK_of_sum` (every `r > 1`); for `σ_{-r}`: `sigmaR_largeOK` (see below) | `ZubBasic.lean`, `Ordinary.lean` |
| Lemma 3.4 | `telescope4`, `tail_le_of_localBound4`, `tail_le_prod`, with `usig_localBound4` and `sigmaR_localBound4` | `Numeric.lean`, `Unitary.lean`, `Ordinary.lean` |
| Proposition 4.1 | `twenty_primes` | `Density.lean` |
| Proposition 4.2 | `density` | `Density.lean` |
| Lemma 5.1 | `sweep_sound`; the procedure is `sweep` | `Count.lean`, `Checker.lean` |
| Section 5, inequalities (5) | `lOK_sound` | `Numeric.lean` |
| Section 5, the count | `count_sound`, `UCert.sound`, `OCert.sound`, and the eight certificates | `Count.lean`, `Unitary.lean`, `Ordinary.lean`, `Certificates.lean` |
| Lemma 7.1 | `five_not_mighty`, `five_mighty`, `seven_not_mighty`, `seven_mighty` | `ZubMighty.lean`, `ZubSixMighty.lean` |
| Lemma 7.2 | `usig_largeOK_of_chain` | `ZubBasic.lean` |
| Proposition 7.3 | `usig_numComponents_le_three` | `ZubUpper.lean` |
| Proposition 7.4 | `usig_five_le_numComponents` | `ZubLower.lean` |
| Proposition 7.5 | `usig_numComponents_le_five` | `ZubSixUpper.lean` |
| Proposition 7.6 | `usig_seven_le_numComponents` | `ZubSixLower.lean` |
| Section 8, identity (16) | `ten_tail_five_eq` | `ZubTenBasic.lean` |
| Lemma 8.1 | (a) `not_stronglyMighty` (from `ten_not_strong`), (b) `stronglyMighty` (from `ten_strong`), (c) `ten_seven_strong`, `ten_four_strong` | `ZubTenMain.lean`, `ZubTenMighty.lean` |
| Proposition 8.2 | (a) `usig_numComponents_le_nine`, (b) `usig_numComponents_le_eleven`; the description by twenty-four intervals is `tenUpper_closure_eq` | `ZubTenUpper.lean` |
| Proposition 8.3 | (a) `usig_nine_le_numComponents`, (b) `usig_eleven_le_numComponents` | `ZubTenLower.lean` |
| proof of Theorem 1.5, exponents `t ≥ -1` | `Nstar_eq_top_of_nonneg`, `Nstar_eq_one` | `ZubSmall.lean`, `ZubSixSmall.lean`, `ZubSixMain.lean` |
| Theorem 1.8 | (a) `card_divisors_lcmUpto_le_Nstar` with `card_divisors_lcmUpto` and `two_pow_primeCounting_le_card`; the two special cases are `two_pow_primeCounting_le_Nstar` and `le_Nstar_of_two_pow`; (b) `Nstar_le_prod_clog`, `Nstar_lt_top` | `LargeLower.lean`, `LargeUpper.lean` |
| Theorem 1.9 | (a) `Nstar_lowerSemicontinuous`, (b) `Nstar_jump` | `LargeJumps.lean` |
| Corollary 1.10 | `infinite_zubrilina_of_bounded_decrease`, `infinite_zubrilina_or_unbounded_decrease` | `LargeJumps.lean` |
| Section 9, the facts on `U(ab)` and `U(p^e)` | `mem_udiv_mul`, `mem_udiv_prime_pow` | `LargeJumps.lean` |
| Lemma 9.1 | `sum_rpow_le_tailB`, `tailB_lt`; the number `τ_q` is `tailB q r` | `LargeLower.lean` |
| Lemma 9.2 | (a) `usig_sep_aux`, (b) `exists_sep_const` with `usig_class_sep` | `LargeLower.lean` |
| Lemma 9.3 | `numComponents_biUnion_eq_sum` | `LargeTopology.lean` |
| Theorem 9.4 | `usig_numComponents_eq_sum` (from `numComponents_closure_image_eq_sum`) | `LargeLower.lean`, `LargeTopology.lean` |
| proof of Theorem 1.8(a) | `udivLe_injOn_divisors_lcmUpto`, `card_le_numComponents_of_injOn` | `LargeLower.lean` |
| Lemma 9.5 | `numComponents_closure_image_lsc` | `LargeSemicont.lean` |
| Lemma 9.6 | `usig_sub_le_zetaR`; `ζ(r)` is `zetaR r = ∑' k : ℕ, k^(-r)` | `LargeSemicont.lean` |
| Proposition 9.7 | `usig_numComponents_lsc` | `LargeSemicont.lean` |
| Proposition 9.8 | `sqrt_lt_card_primes` | `LargeUpper.lean` |
| proof of Theorem 1.8(b) | `usig_largeOK_of_large`, `numComponents_biUnion_Icc_le` | `LargeUpper.lean` |
| Lemma 9.10 | (a) `class_two_pow_eq`, `numComponents_class_two_pow`; (b) `Nstar_eq_mul_add`; the set `R` is `oddCore (2 ^ J)` | `LargeJumps.lean` |
| proof of Theorem 1.9(b) | `coreCount_le_Nstar`, `le_coreCount`, `coreCount_lsc`, `classCount_lsc` | `LargeJumps.lean` |
| Theorem 1.11 | (a) `Nsqf_eq_one`, `Nsqf_eq_top`; (b) `Nsqf_eq_two_pow_mul`; (c) `Nsqf_le_two_pow`, `Nsqf_lt_top`, `two_pow_primeCounting_dvd`, `two_pow_primeCounting_le_Nsqf`; (d) `Nsqf_value_le_of_not_dvd` (the case of an exponent `-r` with `r > 1` is `Nsqf_le_of_not_dvd`) | `LargeSquarefree.lean` |
| Corollary 1.12 | (a) `finite_Nsqf_values_not_dvd`, (b) `exists_odd_not_Nsqf_value`, (c) `Nsqf_values_density_zero` | `LargeSquarefree.lean` |
| Theorem 1.13 | (a) `Ninf_eq_one`, `Ninf_eq_top`; (b) `Ninf_eq_two_pow_mul`; (c) `Ninf_le_two_pow`, `Ninf_lt_top`, `two_pow_infCount_dvd`, `two_pow_infCount_le_Ninf`; (d) `Ninf_value_le_of_not_dvd`; (e) `finite_Ninf_values_not_dvd`, `exists_odd_not_Ninf_value`, `Ninf_values_density_zero` | `LargeInfinitary.lean` |
| Section 1, infinitary divisors | the definition is `IsInfDivisor` (with `infDivisors`, `infSigma`); `Λ_∞` is `infPrimes`, `I(n)` is `infFactors n` (`mem_infFactors`, `infFactors_subset`), `π_∞(Q)` is `infCount Q` (`infCount_eq_ncard`), `ℕ^∞_Q` is `infCore Q`; the inequality `π_∞(Q) ≥ π(Q)` is `primeCounting_le_infCount` | `LargeInfinitary.lean` |
| Section 10, notation | `Φ_t(F)` is `binVal t F`, `V_Λ(t)` is `binRange Λ t`, `𝒩_Λ(t)` is `Nbin Λ t`, `π_Λ(Q)` is `binCount Λ Q` (`binCount_eq_ncard`), `Λ_{>Q}` is `binAbove Λ Q`; "distinct subset products" is `ProdInj Λ`, which passes to subsets by `ProdInj.mono` | `LargeBinary.lean` |
| Theorem 10.1 | (a) `Nbin_eq_one`, `Nbin_eq_top`; (b) `Nbin_eq_two_pow_mul`; (c) `Nbin_le_two_pow`, `Nbin_lt_top`, `two_pow_binCount_dvd`, `two_pow_binCount_le_Nbin`; (d) `Nbin_value_le_of_not_dvd` (the case of an exponent `-r` with `r > 1` is `Nbin_le_of_not_dvd`) | `LargeBinary.lean` |
| Corollary 10.2 | (a) `finite_Nbin_values_not_dvd`, (b) `exists_odd_not_Nbin_value`, (c) `Nbin_values_density_zero` (from `density_zero_of_finite_not_dvd`); the inequality `π_Λ(Q) ≥ π(Q)` is `primeCounting_le_binCount` | `LargeBinary.lean`, `LargeSquarefree.lean` |
| Lemma 10.3 | (a) `sum_subProds`, (b) `mem_subProds_iff`; the set `D(F)` is `subProds F` | `LargeBinary.lean` |
| Lemma 10.4 | (a) `binRange_eq_biUnion`, `exists_of_mem_bin_piece`; (b) `exists_binVal_class_sep` (from `sum_rpow_sep_aux`, `binVal_class_sep` and `exists_sep_const`) | `LargeBinary.lean` |
| Lemma 10.5 | (a) `binVal_dense` (from `binVal_le_exp_sum`, `binVal_tail_small`, `binVal_dense_aux`); (b) `isPreconnected_closure_binRange_above` | `LargeBinary.lean` |
| proof of Theorem 10.1 | (a) `zubSmall_dense_squarefree`, `numComponents_closure_eq_top`; (c) `exists_primes_above` (from `rpow_le_sum_primes_Ioc`), `Nbin_le_two_pow_of_forall`, `numComponents_biUnion_le_card`; finiteness is `exists_Nbin_eq` | `LargeBinary.lean`, `ZubSmall.lean`, `LargeSquarefree.lean`, `LargeUpper.lean` |
| proof of Theorem 1.11 and of Corollary 1.12 | `prodInj_primes`, `binRange_primes`, `binRange_primes_above`, `Nbin_primes`, `Nbin_primes_above`, `binCount_primes` | `LargeBinary.lean`, `LargeInfinitary.lean` |
| Section 10, infinitary divisors | the reformulation "`d ∣ n` and `I(d) ⊆ I(n)`" is `isInfDivisor_iff_infFactors_subset` | `LargeInfinitary.lean` |
| Lemma 10.6 | (a) `prod_infFactors`, `infFactors_prod`, `prodInj_infPrimes` (from `factorization_prod_infPrimes`, `mem_iff_testBit_factorization_prod`); (b) `infDivisors_eq_subProds`, `infSigma_eq_prod`; (c) `posRange_infSigma`, `image_infCore` | `LargeInfinitary.lean` |
| proof of Theorem 1.13 | `Ninf_eq_Nbin`, `NinfCore_eq_Nbin`, `prime_mem_infPrimes` | `LargeInfinitary.lean` |
| instances of Theorems 1.11(c) and 1.13(c) quoted in Section 1, in Remarks 10.7 and 10.8 and in Question 11.6 | `N_sf(-r)` is even for `r ≥ 3` and divisible by 4 for `r ≥ 4`: `two_dvd_Nsqf`, `four_dvd_Nsqf`; the same for `𝒩^∞(-r)`, which is divisible by 8 for `r ≥ 5`: `two_dvd_Ninf`, `four_dvd_Ninf`, `eight_dvd_Ninf` (from `mem_infPrimes_of_le_four`, `infCount_of_le_four`) | `LargeSquarefree.lean`, `LargeInfinitary.lean` |

The statements are formalized in the generality in which the paper uses them:

* Theorem 2.3 and Lemmas 2.1, 3.1, 3.2 and 5.1 are proved in general.
* For `σ*_{-r}`, Lemma 3.3 and hypothesis (C) (`usig_tail_small`) are proved for every `r > 1`.
* For `σ_{-r}`, Lemma 3.3 and hypothesis (C) are only proved in the case needed for
  Theorem 1.3: `sigmaR_largeOK` gives hypothesis (B) for the primes `q > 19` when
  `4 ≤ r ≤ 108/25` (it combines Lemma 3.3 with Proposition 4.2), and hypothesis (C) follows from
  `hsmall_of_localBound4` when `r ≥ 4`.
* Lemma 3.4 is proved for every multiplicative function whose local factors satisfy
  `f(q^e) ≤ q^4 / (q^4 - 1)` (`LocalBound4`), which covers both divisor functions when `r ≥ 4`.
* The formal statements about mighty primes refer to the supremum `T_p`.  The product formula
  `T_p = ∏_{q > p} (1 + q^(-r))` is not formalized, and it is not needed.
* Propositions 8.2 and 8.3 are stated in Lean with the condition on the prime 5 written out;
  by `stronglyMighty_iff` (which rests on the identity `T_5 = (1 + 7^(-r)) T_7`) this is the
  condition `StronglyMighty r` or its negation.
* The decimal values quoted in the proofs (for instance "the sum is 1.0527…") are not
  formalized as such; the formal proofs establish the inequalities in which they occur.
* In Section 9 the numbers of components are elements of `ℕ∞`, and all the statements hold with
  that meaning; finiteness of `N*(-r)` is `Nstar_lt_top`.  The classes of Theorem 9.4 are indexed
  in Lean by all subsets of `{0, …, Q}` (`(Finset.range (Q + 1)).powerset`); the subsets that are
  not of the form `udivLe Q n` (for instance those containing 0) give empty classes, which have
  no components.  The set `𝒜` of Lemma 9.10 is `otherClasses J`.
* In Theorem 1.8 the numbers `⌊log Q / log p⌋` and `⌈log P' / log p⌉` are `Nat.log p Q` and
  `Nat.clog p P'`, the products run over `Nat.primesLE`, and `Nat.lcmUpto Q` is the least common
  multiple of `1, …, Q`.  The bound `N*(-r) ≥ 2^π(r-1)` is `two_pow_primeCounting_le_Nstar` with
  `Q = ⌊r - 1⌋`.  Proposition 9.8 is stated with the integer square root
  (`Nat.sqrt (2 * n) < …`), which is equivalent.
* Lower semicontinuity is formalized in the form "if `k ≤ ν` at `r₀`, then `k ≤ ν` near `r₀`"
  for natural numbers `k` (`usig_numComponents_lsc`, `Nstar_lsc`), and for `N*` also in the form
  stated in Theorem 1.9(a) (`Nstar_lowerSemicontinuous`).  Lemma 9.5 is proved for real functions
  on an arbitrary type.

* In Theorems 1.11, 1.13 and 10.1 and in Corollaries 1.12 and 10.2 the numbers of components are
  elements of `ℕ∞`, `π(Q)` is `Nat.primeCounting Q`, and a value `m` is a natural number with
  `Nsqf t = m` (respectively `Ninf t = m`, `Nbin Λ t = m`).  The density statements say that the
  number of the `m < x` (`m ∈ Finset.range x`) that are values, divided by `x`, tends to `0`.
* In Section 10 the set `Λ` is a set of natural numbers.  The hypothesis that `Λ` is a set of
  integers greater than 1 with distinct subset products is expressed by `ProdInj Λ` together with
  `∀ q ∈ Λ, 0 < q` (a set with `ProdInj` does not contain 1).  Theorem 10.1(a), the inequality
  and the finiteness in Theorem 10.1(c), and Lemma 10.5 are proved for every set of natural
  numbers (containing all primes, in the first two cases); Theorem 10.1(b) and Lemmas 10.3 and
  10.4(b) are proved without the hypothesis on the primes.  The classes of Lemma 10.4 are indexed
  by the subsets of `binLe Λ Q`, the finite set of the elements of `Λ` that are at most `Q`, and
  Lemma 10.4(b) is proved for any two different finite sets `a ≠ b` in place of `T ≠ T'`, the
  class of `F` being `F.filter (· ≤ Q)`.  In Lemma 10.5(b), "interval" is `IsPreconnected`.
* Theorem 1.11 and Corollary 1.12 are formalized twice: directly in `LargeSquarefree.lean`, where
  the upper bound is obtained from Theorem 2.3 applied to `sqfSigma (-r)`, and as the case of
  Theorem 10.1 and Corollary 10.2 in which `Λ` is the set of all primes (`Nbin_primes`,
  `Nbin_primes_above`, `binCount_primes`, `prodInj_primes`).  The paper gives the second proof.
* In Lemma 10.6 and in Theorem 1.13 the positive integers are the natural numbers `n ≠ 0`.  The
  infinitary divisors are defined by the binary digits of the exponents (`IsInfDivisor`, with
  `Nat.testBit`); `infDivisors_eq_subProds` and `isInfDivisor_iff_infFactors_subset` relate this
  definition to the factorization into the numbers `p^(2^j)`.

Not formalized: Remarks 3.5, 5.2, 7.7, 8.4, 9.9, 9.11, 10.7, 10.8 and 10.9, Section 6, Section 11,
Figure 1, and the two columns of margins in Table 1 (the column `N` of that table is Theorem 1.3).
In particular the improved upper bound of Remark 9.9, the statements on the ordinary divisor
function in Remark 9.11, the formula for `N*(-r)` in Remark 10.7, the numerical values of
`Nsqf (-r)` and the refinement of Theorem 1.11(b) in Remark 10.8, the numerical values of
`Ninf (-r)`, the identity `∏_{q ∈ Λ_∞} (1 + q^(-r)) = ζ(r)` and the description of the values of
`σ^∞_t` at the integers that are not divisible by a `2^k`th power of a prime in Remark 10.9, and
the decreases and the odd values of `N*(-r)` reported in Section 11 are not formalized.

## Files

| file | contents |
|---|---|
| `Checker.lean` | the executable certificate checker on natural numbers (merge sort, interval sweep) |
| `Defs.lean` | real-number definitions: divisor functions, number of components, rough numbers, tails, options |
| `Tail.lean` | basic properties of the tails `T_k` |
| `Structure.lean` | the structure theorem `closure_posRange_eq` |
| `Count.lean` | soundness of the sweep: `sweep_sound`, `count_sound` |
| `Numeric.lean` | certified integer bounds for `m^(-a/b)`, primality by trial division, tail bounds |
| `DensityData.lean`, `Density.lean` | at least 20 primes in `(n, 2n]` for `n ≥ 1152` (`twenty_primes`), and `density` |
| `Unitary.lean`, `Ordinary.lean` | the two divisor functions: multiplicativity, local factors, valid options, `UCert.sound`, `OCert.sound` |
| `Certificates.lean` | the eight certificates and the proofs (`decide +kernel`) that the checker accepts them |
| `Main.lean` | the final statements on non-monotonicity |
| `ZubBasic.lean` | `σ*_{-r}` for all `r > 1`: boundedness, small tails, large primes; tools for bounding the number of components from above and from below |
| `ZubMighty.lean`, `ZubSixMighty.lean` | where the primes 5 and 7 are mighty (`five_not_mighty`, `five_mighty`, `seven_not_mighty`, `seven_mighty`) |
| `ZubUpper.lean`, `ZubSixUpper.lean` | at most 3 components if 5 is not mighty; at most 5 if 7 is not mighty |
| `ZubLower.lean`, `ZubSixLower.lean` | at least 5 components if 5 is mighty; at least 7 if 7 is mighty |
| `ZubSmall.lean`, `ZubSixSmall.lean` | the exponents `t ≥ -1` (the density statement for `-1 ≤ t < 0` is proved with squarefree arguments: `zubSmall_dense_squarefree`) |
| `ZubMain.lean`, `ZubSixMain.lean` | the final statements on the numbers 4 and 6 |
| `ZubTenData.lean`, `ZubTenBasic.lean` | tables of bounds for `q^(-5/2)` and `q^(-21/8)` over the primes `7 < q ≤ 2000`; bounds for the tails `T_P` from such tables (`ten_tail_ge`, `ten_tail_le`); `ten_tail_five_eq` |
| `ZubTenMighty.lean` | where 5 is strongly mighty (`ten_not_strong`, `ten_strong`), and the two inequalities of Lemma 8.1(c) |
| `ZubTenUpper.lean` | the closure as a union of twenty-four intervals for `1 < r ≤ 21/8`; at most 9 components if 5 is not strongly mighty; at most 11 for `5/2 ≤ r ≤ 21/8` |
| `ZubTenLower.lean` | at least 9 components for `r ≥ 5/2`; at least 11 if 5 is strongly mighty |
| `ZubTenMain.lean` | the final statements on the number 10 |
| `LargeTopology.lean` | components of a finite union of pairwise separated sets; invariance of the number of components under `x ↦ c x` |
| `LargeLower.lean` | the tail estimate, the separation of the classes `{n : udivLe Q n = a}` for `r ≥ Q + 1`, the decomposition `usig_numComponents_eq_sum`, and the lower bounds for `N*(-r)` |
| `LargeSemicont.lean` | lower semicontinuity of the number of components under uniform perturbations and in the exponent `r` |
| `LargeUpper.lean` | more than `√(2n)` primes in `(n, 2n]` for `n ≥ 3042`; the estimate `rpow_le_sum_primes_Ioc`; the upper bound `Nstar_le_prod_clog`; finiteness of `N*(-r)` |
| `LargeJumps.lean` | unitary divisors of coprime products; the classes `{1, 2^j}`; `Nstar_jump`; the relation with Defant's conjecture on unitary Zubrilina numbers |
| `LargeSquarefree.lean` | squarefree arguments: the classes by the set of prime divisors `≤ Q`, the identity `Nsqf_eq_two_pow_mul`, the upper bound `Nsqf_le_two_pow` (the structure theorem for `sqfSigma`), the exponents `t ≥ -1`, and the statements on the set of values of `Nsqf` |
| `LargeBinary.lean` | sets `Λ` of natural numbers whose finite subsets have pairwise different products: the sums over the subset products, the separation of the classes for `r ≥ Q + 1`, the identity `Nbin_eq_two_pow_mul`, the interval lemma `binVal_dense` and the upper bound `Nbin_le_two_pow`, the exponents `t ≥ -1`, the statements on the set of values of `Nbin Λ`, and the case of the set of all primes |
| `LargeInfinitary.lean` | the infinitary divisor functions: the integers `p^(2^j)`, the factorization of an integer into distinct numbers of this form, infinitary divisors and the product formula `infSigma_eq_prod`, and the statements on `Ninf` |

## Checking

Toolchain: `leanprover/lean4:v4.37.0-rc2` with the matching Mathlib tag (see `lean-toolchain` and
`lakefile.toml`).

```bash
lake exe cache get   # download the precompiled Mathlib
lake build           # about ten minutes
lake env lean Audit.lean
```

`Audit.lean` prints the axioms used by the main theorems (269 statements); each line should read
`depends on axioms: [propext, Classical.choice, Quot.sound]`.
The development contains no `sorry`, no additional axioms and no `native_decide`: all the finite
computations are evaluated by the Lean kernel.

`lake build` prints many warnings and no errors.  The warnings are of three kinds, all harmless:
Mathlib's style linters (the files have no Mathlib copyright header; the generated data files
`Certificates.lean`, `DensityData.lean` and `ZubTenData.lean` have long lines), and Lake's repeated note that Mathlib
"is designed for use with the module system".  To see only what matters:

```bash
lake build 2>&1 | grep -E "error|sorry|Build completed"
```

which should print a single line, beginning with `Build completed successfully`.

The certificates in `Certificates.lean` and the table in `DensityData.lean` were generated by
`../numerics/gen_lean.py`; `../numerics/refcheck.py` checks the same certificates independently
in exact integer arithmetic.  The tables in `ZubTenData.lean` were generated by
`../numerics/gen_ten.py`.  `../numerics/zubrilina.py` and `../numerics/ten.py` recompute
(non-rigorously, with mpmath) the numbers quoted in Sections 7 and 8 of the paper and search the
ten gaps for values by brute force.  `../numerics/decreases.py` produces the (non-rigorous)
numbers on the decreases and on the odd values of `N*(-r)` for `4.6 < r ≤ 7.6` quoted in
Section 11; its output is in `../numerics/decreases_scan.txt`, `../numerics/decreases_hp.txt` and
`../numerics/decreases_parity.txt`.  `../numerics/squarefree.py` produces the (non-rigorous)
values of `Nsqf (-r)` quoted in Remark 10.8; its output is in `../numerics/squarefree_out.txt`.
`../numerics/infinitary.py` produces the (non-rigorous) values of `Ninf (-r)` quoted in
Remark 10.9, and compares the definition of the infinitary divisors by binary digits with the
product formula for `n ≤ 2000`; its output is in `../numerics/infinitary_out.txt`.

## License

Apache License, Version 2.0; see the file `LICENSE` at the top of the repository.
