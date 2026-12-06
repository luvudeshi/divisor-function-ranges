/-
The unitary divisor function `σ*_t` for exponents `t ≥ 0`: the closure of the range of `σ*_t` has
at least `k` connected components for every natural number `k`
(`sixSmall_natCast_le_of_nonneg`), i.e. it has infinitely many connected components
(`sixSmall_numComponents_eq_top_of_nonneg`).  In particular it has at least seven
(`unitary_seven_le_numComponents_of_nonneg`).

* For `t > 0` only finitely many `n` have `σ*_t(n) ≤ c` (`sixSmall_finite_le`), because
  `σ*_t(n) ≥ 1 + n^t` for `n ≥ 2`.  Hence every value is isolated from below by a gap in the
  range (`sixSmall_exists_gap`), and the strictly increasing values `σ*_t(2^i)`,
  `i = 0, 1, 2, …`, lie in pairwise different components (`sixSmall_natCast_le_of_pos`).
* For `t = 0` the values are powers of two, `σ*_0(n) = 2^ω(n)`, and every power of two `2^k` is
  attained, namely at any product of `k` distinct primes (`sixSmall_exists_usig_zero_eq`).  The
  value `2^i` is separated from the larger powers of two by the point `3 * 2^i / 2` of the gap
  `(2^i, 2^(i+1))` (`sixSmall_natCast_le_zero`).
-/
import UnitaryRanges.ZubSmall

namespace DivRanges

open Set

/-! ### The case `t > 0` -/

/-- For `t > 0` and every real `c`, only finitely many positive integers `n` have
`σ*_t(n) ≤ c`: indeed `σ*_t(n) ≥ 1 + n^t` for `n ≥ 2`, and `n^t → ∞`. -/
theorem sixSmall_finite_le {t : ℝ} (ht : 0 < t) (c : ℝ) :
    {n : ℕ | 0 < n ∧ unitarySigma t n ≤ c}.Finite := by
  -- `c < n^t` for all `n ≥ N`
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → c < (n : ℝ) ^ t :=
    Filter.eventually_atTop.1 (((tendsto_rpow_atTop ht).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_gt_atTop c)
  -- so `σ*_t(n) ≤ c` forces `n < max N 2`
  refine (Set.finite_lt_nat (max N 2)).subset fun n hn => ?_
  change n < max N 2
  by_contra hcon
  have hle : max N 2 ≤ n := not_lt.1 hcon
  have h1 := hN n ((le_max_left N 2).trans hle)
  have h2 := zubSmall_one_add_rpow_le t ((le_max_right N 2).trans hle)
  linarith [hn.2]

/-- For `t > 0`, every value `σ*_t(n₀)` is isolated from below in the range of `σ*_t`: for every
`x < σ*_t(n₀)` there is a point `g` with `x < g < σ*_t(n₀)` outside the closure of the range.
Indeed, among the finitely many values in `(x, σ*_t(n₀)]` there is a least one `m`, the interval
`(x, m)` contains no value, and `g = (x + m) / 2` works. -/
theorem sixSmall_exists_gap {t : ℝ} (ht : 0 < t) {x : ℝ} {n₀ : ℕ} (hn₀ : 0 < n₀)
    (hx : x < unitarySigma t n₀) :
    ∃ g : ℝ, g ∉ closure (posRange (unitarySigma t)) ∧ x < g ∧ g < unitarySigma t n₀ := by
  -- the finitely many `n` with `x < σ*_t(n) ≤ σ*_t(n₀)`
  have hfin : {n : ℕ | 0 < n ∧ x < unitarySigma t n ∧
      unitarySigma t n ≤ unitarySigma t n₀}.Finite :=
    (sixSmall_finite_le ht (unitarySigma t n₀)).subset fun n hn => ⟨hn.1, hn.2.2⟩
  -- one of them, `a`, has the least value `m = σ*_t(a)`
  obtain ⟨a, ⟨-, hxa, hay⟩, hmin⟩ :=
    Set.exists_min_image _ (unitarySigma t) hfin ⟨n₀, hn₀, hx, le_rfl⟩
  refine ⟨(x + unitarySigma t a) / 2, ?_, by linarith, by linarith⟩
  -- no value lies in `(x, m)`: it would be a value in `(x, σ*_t(n₀)]` smaller than `m`
  refine not_mem_closure_posRange_of_gap (a := x) (b := unitarySigma t a) (by linarith)
    (by linarith) fun n hn => ?_
  by_contra hcon
  rw [not_or, not_le, not_le] at hcon
  have h := hmin n ⟨hn, hcon.1, by linarith⟩
  linarith

/-- For `t > 0` the values `σ*_t(2^i)` (namely `1` for `i = 0` and `1 + (2^i)^t` for `i ≥ 1`)
are strictly increasing in `i`. -/
theorem sixSmall_usig_two_pow_lt {t : ℝ} (ht : 0 < t) {i j : ℕ} (hij : i < j) :
    unitarySigma t (2 ^ i) < unitarySigma t (2 ^ j) := by
  rw [unitarySigma_prime_pow t Nat.prime_two (Nat.zero_lt_of_lt hij)]
  rcases Nat.eq_zero_or_pos i with hi | hi
  · rw [hi, pow_zero, (unitarySigma_isMul t).map_one]
    have h : 0 < (((2 : ℕ) : ℝ) ^ j) ^ t := Real.rpow_pos_of_pos (by positivity) t
    linarith
  · rw [unitarySigma_prime_pow t Nat.prime_two hi]
    have h : (((2 : ℕ) : ℝ) ^ i) ^ t < (((2 : ℕ) : ℝ) ^ j) ^ t :=
      Real.rpow_lt_rpow (by positivity) (pow_lt_pow_right₀ (by norm_num) hij) ht
    linarith

/-- For `t > 0` the closure of the range of `σ*_t` has at least `k` connected components, for
every natural number `k`: the `k` values `σ*_t(2^i)`, `i < k`, are pairwise separated by gaps. -/
theorem sixSmall_natCast_le_of_pos {t : ℝ} (ht : 0 < t) (k : ℕ) :
    (k : ℕ∞) ≤ numComponents (closure (posRange (unitarySigma t))) :=
  le_numComponents_of_separated (fun i : Fin k => unitarySigma t (2 ^ (i : ℕ)))
    (fun _ => mem_closure_posRange (by positivity))
    (fun _ _ hij => sixSmall_exists_gap ht (by positivity)
      (sixSmall_usig_two_pow_lt ht (Fin.lt_def.1 hij)))

/-! ### The case `t = 0` -/

/-- Every power of two is a value of `σ*_0`: `σ*_0(n) = 2^k` when `n` is a product of `k`
distinct primes. -/
theorem sixSmall_exists_usig_zero_eq (k : ℕ) :
    ∃ n : ℕ, 0 < n ∧ unitarySigma 0 n = 2 ^ k := by
  obtain ⟨s, hs, hcard⟩ := Nat.infinite_setOfPred_prime.exists_subset_card_eq k
  have hpr : ∀ p ∈ s, p.Prime := fun p hp => hs hp
  have hpos : 0 < ∏ p ∈ s, p := Finset.prod_pos fun p hp => (hpr p hp).pos
  refine ⟨∏ p ∈ s, p, hpos, ?_⟩
  rw [zubSmall_usig_zero_eq hpos, Nat.primeFactors_prod hpr, hcard]

/-- The closure of the range of `σ*_0` (the set of powers of two) has at least `k` connected
components, for every natural number `k`: the value `2^i` is separated from the larger values
`2^j` by the point `3 * 2^i / 2` of the gap `(2^i, 2^(i+1))`. -/
theorem sixSmall_natCast_le_zero (k : ℕ) :
    (k : ℕ∞) ≤ numComponents (closure (posRange (unitarySigma 0))) := by
  refine le_numComponents_of_separated (fun i : Fin k => (2 : ℝ) ^ (i : ℕ)) (fun i => ?_) ?_
  · obtain ⟨n, hn, h⟩ := sixSmall_exists_usig_zero_eq (i : ℕ)
    rw [← h]
    exact mem_closure_posRange hn
  · intro i j hij
    have hpos : (0 : ℝ) < 2 ^ (i : ℕ) := by positivity
    have hsucc : (2 : ℝ) ^ ((i : ℕ) + 1) = 2 * 2 ^ (i : ℕ) := pow_succ' 2 (i : ℕ)
    have hle : (2 : ℝ) ^ ((i : ℕ) + 1) ≤ 2 ^ (j : ℕ) :=
      pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt (Fin.lt_def.1 hij))
    refine ⟨3 * 2 ^ (i : ℕ) / 2, ?_, by linarith, by linarith⟩
    exact not_mem_closure_posRange_of_gap (a := 2 ^ (i : ℕ)) (b := 2 ^ ((i : ℕ) + 1))
      (by linarith) (by linarith) (zubSmall_zero_gap (i : ℕ))

/-! ### The case `t ≥ 0` -/

/-- For `t ≥ 0` the closure of the range of `σ*_t` has at least `k` connected components, for
every natural number `k`. -/
theorem sixSmall_natCast_le_of_nonneg {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    (k : ℕ∞) ≤ numComponents (closure (posRange (unitarySigma t))) := by
  rcases ht.eq_or_lt with h | h
  · rw [← h]
    exact sixSmall_natCast_le_zero k
  · exact sixSmall_natCast_le_of_pos h k

/-- For `t ≥ 0` the closure of the range of `σ*_t` has infinitely many connected components. -/
theorem sixSmall_numComponents_eq_top_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    numComponents (closure (posRange (unitarySigma t))) = ⊤ :=
  ENat.eq_top_iff_forall_ge.2 (sixSmall_natCast_le_of_nonneg ht)

/-- For `t ≥ 0` the closure of the range of `σ*_t` has at least seven connected components. -/
theorem unitary_seven_le_numComponents_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    7 ≤ numComponents (closure (posRange (unitarySigma t))) := by
  exact_mod_cast sixSmall_natCast_le_of_nonneg ht 7

end DivRanges
