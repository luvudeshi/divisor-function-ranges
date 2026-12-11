/-
The unitary divisor function `σ*_t` for exponents `t ≥ -1`.

* For `t ≥ 0` the closure of the range of `σ*_t` has at least five connected components
  (`unitary_five_le_numComponents_of_nonneg`): for `t > 0` the values at `n = 1, 2, 3, 4, 5` are
  separated by gaps, and for `t = 0` the values are the powers of two.
* For `-1 ≤ t < 0` the closure of the range of `σ*_t` is `[1, ∞)`
  (`zubSmall_closure_eq_Ici`), which has exactly one connected component
  (`unitary_numComponents_eq_one`).
-/
import UnitaryRanges.ZubBasic
import Mathlib.NumberTheory.SumPrimeReciprocals

namespace DivRanges

open Set

/-! ### The case `t ≥ 0`: at least five components -/

/-- For `n ≥ 2` the divisors `1` and `n` are distinct unitary divisors of `n`, hence
`σ*_t(n) ≥ 1 + n^t`. -/
theorem zubSmall_one_add_rpow_le (t : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    1 + (n : ℝ) ^ t ≤ unitarySigma t n := by
  unfold unitarySigma
  have hsub : ({1, n} : Finset ℕ) ⊆ n.divisors.filter (fun d => Nat.Coprime d (n / d)) := by
    intro d hd
    rw [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Finset.mem_filter, Nat.mem_divisors]
    rcases hd with rfl | rfl
    · exact ⟨⟨one_dvd _, by omega⟩, Nat.coprime_one_left _⟩
    · refine ⟨⟨dvd_rfl, by omega⟩, ?_⟩
      rw [Nat.div_self (by omega)]
      exact Nat.coprime_one_right _
  have h1n : (1 : ℕ) ≠ n := by omega
  calc 1 + (n : ℝ) ^ t = ∑ d ∈ ({1, n} : Finset ℕ), (d : ℝ) ^ t := by
        rw [Finset.sum_pair h1n, Nat.cast_one, Real.one_rpow]
    _ ≤ ∑ d ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d)), (d : ℝ) ^ t :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun d _ _ => Real.rpow_nonneg (Nat.cast_nonneg d) t)

/-- `σ*_t(p) = 1 + p^t` for a prime `p` and an arbitrary real exponent `t`. -/
theorem zubSmall_usig_prime (t : ℝ) {p : ℕ} (hp : p.Prime) :
    unitarySigma t p = 1 + (p : ℝ) ^ t := by
  have h := unitarySigma_prime_pow t hp (e := 1) one_pos
  rwa [pow_one, pow_one] at h

/-- For `t > 0`, if `σ*_t(n) ≤ a` for all `n ≤ k`, then the interval `(a, 1 + (k+1)^t)` contains
no value of `σ*_t`. -/
theorem zubSmall_gap_of_pos {t : ℝ} (ht : 0 < t) {k : ℕ} (hk : 1 ≤ k) {a c : ℝ}
    (hc : c = (k : ℝ) + 1) (hmono : ∀ n : ℕ, 0 < n → n ≤ k → unitarySigma t n ≤ a)
    (n : ℕ) (hn : 0 < n) : unitarySigma t n ≤ a ∨ 1 + c ^ t ≤ unitarySigma t n := by
  rcases Nat.lt_or_ge k n with h | h
  · right
    have h2 : 2 ≤ n := by omega
    have hle : c ≤ (n : ℝ) := by
      rw [hc]
      exact_mod_cast h
    have hc0 : 0 ≤ c := by
      rw [hc]
      positivity
    have hpow : c ^ t ≤ (n : ℝ) ^ t := Real.rpow_le_rpow hc0 hle ht.le
    linarith [zubSmall_one_add_rpow_le t h2]
  · exact Or.inl (hmono n hn h)

/-- The case `t > 0`: the values `σ*_t(n) = 1, 1 + 2^t, 1 + 3^t, 1 + 4^t, 1 + 5^t` at
`n = 1, 2, 3, 4, 5` are separated by gaps in the range. -/
theorem zubSmall_five_le_of_pos {t : ℝ} (ht : 0 < t) :
    5 ≤ numComponents (closure (posRange (unitarySigma t))) := by
  -- the first five values
  have e1 : unitarySigma t 1 = 1 := (unitarySigma_isMul t).map_one
  have e2 : unitarySigma t 2 = 1 + (2 : ℝ) ^ t := by
    simpa using zubSmall_usig_prime t Nat.prime_two
  have e3 : unitarySigma t 3 = 1 + (3 : ℝ) ^ t := by
    simpa using zubSmall_usig_prime t Nat.prime_three
  have e4 : unitarySigma t 4 = 1 + (4 : ℝ) ^ t := by
    have h := unitarySigma_prime_pow t Nat.prime_two (e := 2) (by norm_num)
    norm_num at h
    exact h
  have e5 : unitarySigma t 5 = 1 + (5 : ℝ) ^ t := by
    simpa using zubSmall_usig_prime t Nat.prime_five
  -- they are strictly increasing
  have p2 : (0 : ℝ) < (2 : ℝ) ^ t := Real.rpow_pos_of_pos (by norm_num) t
  have l23 : (2 : ℝ) ^ t < (3 : ℝ) ^ t := Real.rpow_lt_rpow (by norm_num) (by norm_num) ht
  have l34 : (3 : ℝ) ^ t < (4 : ℝ) ^ t := Real.rpow_lt_rpow (by norm_num) (by norm_num) ht
  have l45 : (4 : ℝ) ^ t < (5 : ℝ) ^ t := Real.rpow_lt_rpow (by norm_num) (by norm_num) ht
  -- the four gaps
  have G1 : ∀ n : ℕ, 0 < n → unitarySigma t n ≤ 1 ∨ 1 + (2 : ℝ) ^ t ≤ unitarySigma t n :=
    zubSmall_gap_of_pos ht (k := 1) (by norm_num) (by norm_num) (by
      intro n hn hle
      interval_cases n
      exact e1.le)
  have G2 : ∀ n : ℕ, 0 < n →
      unitarySigma t n ≤ 1 + (2 : ℝ) ^ t ∨ 1 + (3 : ℝ) ^ t ≤ unitarySigma t n :=
    zubSmall_gap_of_pos ht (k := 2) (by norm_num) (by norm_num) (by
      intro n hn hle
      interval_cases n
      · rw [e1]; linarith
      · exact e2.le)
  have G3 : ∀ n : ℕ, 0 < n →
      unitarySigma t n ≤ 1 + (3 : ℝ) ^ t ∨ 1 + (4 : ℝ) ^ t ≤ unitarySigma t n :=
    zubSmall_gap_of_pos ht (k := 3) (by norm_num) (by norm_num) (by
      intro n hn hle
      interval_cases n
      · rw [e1]; linarith
      · rw [e2]; linarith
      · exact e3.le)
  have G4 : ∀ n : ℕ, 0 < n →
      unitarySigma t n ≤ 1 + (4 : ℝ) ^ t ∨ 1 + (5 : ℝ) ^ t ≤ unitarySigma t n :=
    zubSmall_gap_of_pos ht (k := 4) (by norm_num) (by norm_num) (by
      intro n hn hle
      interval_cases n
      · rw [e1]; linarith
      · rw [e2]; linarith
      · rw [e3]; linarith
      · exact e4.le)
  -- five points of the closure of the range ...
  have m1 : (1 : ℝ) ∈ closure (posRange (unitarySigma t)) := by
    have h := mem_closure_posRange (f := unitarySigma t) (n := 1) one_pos
    rwa [e1] at h
  have m2 : 1 + (2 : ℝ) ^ t ∈ closure (posRange (unitarySigma t)) := by
    have h := mem_closure_posRange (f := unitarySigma t) (n := 2) (by norm_num)
    rwa [e2] at h
  have m3 : 1 + (3 : ℝ) ^ t ∈ closure (posRange (unitarySigma t)) := by
    have h := mem_closure_posRange (f := unitarySigma t) (n := 3) (by norm_num)
    rwa [e3] at h
  have m4 : 1 + (4 : ℝ) ^ t ∈ closure (posRange (unitarySigma t)) := by
    have h := mem_closure_posRange (f := unitarySigma t) (n := 4) (by norm_num)
    rwa [e4] at h
  have m5 : 1 + (5 : ℝ) ^ t ∈ closure (posRange (unitarySigma t)) := by
    have h := mem_closure_posRange (f := unitarySigma t) (n := 5) (by norm_num)
    rwa [e5] at h
  -- ... separated by the midpoints of the four gaps
  have n1 : (1 + (1 + (2 : ℝ) ^ t)) / 2 ∉ closure (posRange (unitarySigma t)) :=
    not_mem_closure_posRange_of_gap (a := 1) (b := 1 + (2 : ℝ) ^ t)
      (by linarith) (by linarith) G1
  have n2 : ((1 + (2 : ℝ) ^ t) + (1 + (3 : ℝ) ^ t)) / 2 ∉ closure (posRange (unitarySigma t)) :=
    not_mem_closure_posRange_of_gap (a := 1 + (2 : ℝ) ^ t) (b := 1 + (3 : ℝ) ^ t)
      (by linarith) (by linarith) G2
  have n3 : ((1 + (3 : ℝ) ^ t) + (1 + (4 : ℝ) ^ t)) / 2 ∉ closure (posRange (unitarySigma t)) :=
    not_mem_closure_posRange_of_gap (a := 1 + (3 : ℝ) ^ t) (b := 1 + (4 : ℝ) ^ t)
      (by linarith) (by linarith) G3
  have n4 : ((1 + (4 : ℝ) ^ t) + (1 + (5 : ℝ) ^ t)) / 2 ∉ closure (posRange (unitarySigma t)) :=
    not_mem_closure_posRange_of_gap (a := 1 + (4 : ℝ) ^ t) (b := 1 + (5 : ℝ) ^ t)
      (by linarith) (by linarith) G4
  exact five_le_numComponents m1 m2 m3 m4 m5 n1 n2 n3 n4 (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

/-- `σ*_0(n) = 2^ω(n)`, where `ω(n)` is the number of distinct prime factors of `n`. -/
theorem zubSmall_usig_zero_eq {n : ℕ} (hn : 0 < n) :
    unitarySigma 0 n = 2 ^ n.primeFactors.card := by
  rw [unitarySigma_eq_prod 0 hn, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [Real.rpow_zero]
  norm_num

/-- The values of `σ*_0` are powers of two, so the interval `(2^j, 2^(j+1))` contains none of
them. -/
theorem zubSmall_zero_gap (j : ℕ) (n : ℕ) (hn : 0 < n) :
    unitarySigma 0 n ≤ 2 ^ j ∨ 2 ^ (j + 1) ≤ unitarySigma 0 n := by
  rw [zubSmall_usig_zero_eq hn]
  rcases Nat.lt_or_ge j n.primeFactors.card with h | h
  · exact Or.inr (pow_le_pow_right₀ (by norm_num) h)
  · exact Or.inl (pow_le_pow_right₀ (by norm_num) h)

/-- The case `t = 0`: the values `1, 2, 4, 8, 16` of `σ*_0` at `n = 1, 2, 6, 30, 210` are
separated by gaps in the range. -/
theorem zubSmall_five_le_zero :
    5 ≤ numComponents (closure (posRange (unitarySigma 0))) := by
  have hf := unitarySigma_isMul 0
  have hp : ∀ p : ℕ, p.Prime → unitarySigma 0 p = 2 := by
    intro p hp
    rw [zubSmall_usig_prime 0 hp, Real.rpow_zero]
    norm_num
  -- the values at `1`, `2`, `6 = 2 * 3`, `30 = 6 * 5`, `210 = 30 * 7`
  have e1 : unitarySigma 0 1 = 1 := hf.map_one
  have e2 : unitarySigma 0 2 = 2 := hp 2 Nat.prime_two
  have e6 : unitarySigma 0 6 = 4 := by
    have h := hf.map_mul 2 3 (by norm_num)
    rw [e2, hp 3 Nat.prime_three] at h
    norm_num at h
    exact h
  have e30 : unitarySigma 0 30 = 8 := by
    have h := hf.map_mul 6 5 (by norm_num)
    rw [e6, hp 5 Nat.prime_five] at h
    norm_num at h
    exact h
  have e210 : unitarySigma 0 210 = 16 := by
    have h := hf.map_mul 30 7 (by norm_num)
    rw [e30, hp 7 (by norm_num)] at h
    norm_num at h
    exact h
  -- five points of the closure of the range ...
  have m1 : (1 : ℝ) ∈ closure (posRange (unitarySigma 0)) := by
    have h := mem_closure_posRange (f := unitarySigma 0) (n := 1) one_pos
    rwa [e1] at h
  have m2 : (2 : ℝ) ∈ closure (posRange (unitarySigma 0)) := by
    have h := mem_closure_posRange (f := unitarySigma 0) (n := 2) (by norm_num)
    rwa [e2] at h
  have m3 : (4 : ℝ) ∈ closure (posRange (unitarySigma 0)) := by
    have h := mem_closure_posRange (f := unitarySigma 0) (n := 6) (by norm_num)
    rwa [e6] at h
  have m4 : (8 : ℝ) ∈ closure (posRange (unitarySigma 0)) := by
    have h := mem_closure_posRange (f := unitarySigma 0) (n := 30) (by norm_num)
    rwa [e30] at h
  have m5 : (16 : ℝ) ∈ closure (posRange (unitarySigma 0)) := by
    have h := mem_closure_posRange (f := unitarySigma 0) (n := 210) (by norm_num)
    rwa [e210] at h
  -- ... separated by points of the gaps `(1, 2)`, `(2, 4)`, `(4, 8)`, `(8, 16)`
  have n1 : (3 / 2 : ℝ) ∉ closure (posRange (unitarySigma 0)) :=
    not_mem_closure_posRange_of_gap (a := 2 ^ 0) (b := 2 ^ (0 + 1)) (by norm_num) (by norm_num)
      (zubSmall_zero_gap 0)
  have n2 : (3 : ℝ) ∉ closure (posRange (unitarySigma 0)) :=
    not_mem_closure_posRange_of_gap (a := 2 ^ 1) (b := 2 ^ (1 + 1)) (by norm_num) (by norm_num)
      (zubSmall_zero_gap 1)
  have n3 : (6 : ℝ) ∉ closure (posRange (unitarySigma 0)) :=
    not_mem_closure_posRange_of_gap (a := 2 ^ 2) (b := 2 ^ (2 + 1)) (by norm_num) (by norm_num)
      (zubSmall_zero_gap 2)
  have n4 : (12 : ℝ) ∉ closure (posRange (unitarySigma 0)) :=
    not_mem_closure_posRange_of_gap (a := 2 ^ 3) (b := 2 ^ (3 + 1)) (by norm_num) (by norm_num)
      (zubSmall_zero_gap 3)
  exact five_le_numComponents m1 m2 m3 m4 m5 n1 n2 n3 n4 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- For `t ≥ 0` the closure of the range of `σ*_t` has at least five connected components. -/
theorem unitary_five_le_numComponents_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    5 ≤ numComponents (closure (posRange (unitarySigma t))) := by
  rcases ht.eq_or_lt with h | h
  · rw [← h]
    exact zubSmall_five_le_zero
  · exact zubSmall_five_le_of_pos h

/-! ### The case `-1 ≤ t < 0`: the closure of the range is `[1, ∞)` -/

/-- A discrete intermediate value property: if `a i ≥ 0` and `∑ a i` diverges, then the partial
products of `∏ (1 + a i)` (which start at `1` and are unbounded) straddle every `v ≥ 1`. -/
theorem zubSmall_exists_prod_le_lt {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (hns : ¬ Summable a) {v : ℝ}
    (hv : 1 ≤ v) :
    ∃ N : ℕ, ∏ i ∈ Finset.range N, (1 + a i) ≤ v ∧
      v < ∏ i ∈ Finset.range (N + 1), (1 + a i) := by
  classical
  have htend := (not_summable_iff_tendsto_nat_atTop_of_nonneg ha).1 hns
  -- some partial product exceeds `v`
  have hex : ∃ N : ℕ, v < ∏ i ∈ Finset.range N, (1 + a i) := by
    obtain ⟨N, hN⟩ := (htend.eventually_gt_atTop v).exists
    refine ⟨N, lt_of_lt_of_le ?_
      (unitary_one_add_sum_le_prod (Finset.range N) a (fun i _ => ha i))⟩
    linarith
  -- take the first one
  have hfind := Nat.find_spec hex
  have hmin : ∀ m : ℕ, m < Nat.find hex → ¬ v < ∏ i ∈ Finset.range m, (1 + a i) :=
    fun m hm => Nat.find_min hex hm
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0, Finset.range_zero, Finset.prod_empty] at hfind
    linarith
  · obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    refine ⟨N, not_lt.1 (hmin N (by omega)), ?_⟩
    rw [← Nat.succ_eq_add_one, ← hN]
    exact hfind

/-- A product of pairwise coprime squarefree numbers is squarefree. -/
theorem squarefree_prod_of_coprime (s : Finset ℕ) (g : ℕ → ℕ)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (g i) (g j))
    (hsq : ∀ i ∈ s, Squarefree (g i)) : Squarefree (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.squarefree_mul_iff]
    refine ⟨Nat.Coprime.prod_right fun j hj => ?_, hsq a (Finset.mem_insert_self a s),
      ih (fun i hi j hj hij => hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
        hij) fun i hi => hsq i (Finset.mem_insert_of_mem hi)⟩
    exact hcop a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj)
      fun h => ha (h ▸ hj)

/-- For `-1 ≤ t < 0` every `v ≥ 1` is approximated from below, with an arbitrarily small error
`ε`, by values of `σ*_t` at products of distinct large primes: all primes `q ≥ M` have
`q^t < ε / v`, the products `∏ (1 + q^t)` over the primes in `[M, M + N)` increase by a factor
less than `1 + ε / v` in each step, and they are unbounded because `∑ q^t` diverges. -/
theorem zubSmall_dense_squarefree {t : ℝ} (ht1 : -1 ≤ t) (ht0 : t < 0) {v : ℝ} (hv : 1 ≤ v)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, Squarefree n ∧ unitarySigma t n ≤ v ∧ v < unitarySigma t n + ε := by
  have hv0 : 0 < v := by linarith
  have hδ0 : 0 < ε / v := div_pos hε hv0
  -- all `q ≥ M` have `q^t < ε / v`
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ q : ℕ, M ≤ q → (q : ℝ) ^ t < ε / v := by
    have h1 : Filter.Tendsto (fun q : ℕ => (q : ℝ) ^ t) Filter.atTop (nhds 0) := by
      have h := (tendsto_rpow_neg_atTop (y := -t) (by linarith)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa [Function.comp_def] using h
    exact Filter.eventually_atTop.1 (h1.eventually (gt_mem_nhds hδ0))
  -- the sum of `q^t` over the primes `q ≥ M` diverges
  have hns0 : ¬ Summable (fun n : ℕ => if n.Prime then (n : ℝ) ^ t else 0) := by
    rw [← Nat.Primes.summable_iff_summable_ite, Nat.Primes.summable_rpow]
    linarith
  set a : ℕ → ℝ := fun i => if (i + M).Prime then ((i + M : ℕ) : ℝ) ^ t else 0 with ha
  have hns : ¬ Summable a := fun h =>
    hns0 ((summable_nat_add_iff (f := fun n : ℕ => if n.Prime then (n : ℝ) ^ t else 0) M).1 h)
  have ha0 : ∀ i, 0 ≤ a i := by
    intro i
    simp only [ha]
    split_ifs
    · exact Real.rpow_nonneg (Nat.cast_nonneg _) t
    · exact le_rfl
  have haδ : ∀ i, a i ≤ ε / v := by
    intro i
    simp only [ha]
    split_ifs
    · exact (hM (i + M) (Nat.le_add_left M i)).le
    · exact hδ0.le
  -- the partial products straddle `v`
  obtain ⟨N, hN1, hN2⟩ := zubSmall_exists_prod_le_lt ha0 hns hv
  -- the partial product is the value of `σ*_t` at the product of the primes in `[M, M + N)`
  set s : Finset ℕ := (Finset.range N).filter (fun i => (i + M).Prime) with hs
  have hprod : ∏ i ∈ Finset.range N, (1 + a i) = unitarySigma t (∏ i ∈ s, (i + M)) := by
    rw [isMul_prod_coprime (unitarySigma_isMul t) s (fun i => i + M)]
    · rw [hs, Finset.prod_filter]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [ha]
      split_ifs with hp
      · rw [zubSmall_usig_prime t hp]
      · rw [add_zero]
    · intro i hi j hj hij
      rw [hs, Finset.mem_filter] at hi hj
      exact (Nat.coprime_primes hi.2 hj.2).2 (by omega)
  refine ⟨∏ i ∈ s, (i + M), ?_, ?_, ?_⟩
  · refine squarefree_prod_of_coprime s (fun i => i + M) (fun i hi j hj hij => ?_) fun i hi => ?_
    · rw [hs, Finset.mem_filter] at hi hj
      exact (Nat.coprime_primes hi.2 hj.2).2 (by omega)
    · rw [hs, Finset.mem_filter] at hi
      exact hi.2.prime.squarefree
  · rw [← hprod]
    exact hN1
  · rw [← hprod]
    rw [Finset.prod_range_succ] at hN2
    have hG0 : 0 ≤ ∏ i ∈ Finset.range N, (1 + a i) :=
      Finset.prod_nonneg fun i _ => by linarith [ha0 i]
    have h1 : (∏ i ∈ Finset.range N, (1 + a i)) * (1 + a N) ≤
        (∏ i ∈ Finset.range N, (1 + a i)) * (1 + ε / v) :=
      mul_le_mul_of_nonneg_left (by linarith [haδ N]) hG0
    have h2 : (∏ i ∈ Finset.range N, (1 + a i)) * (ε / v) ≤ v * (ε / v) :=
      mul_le_mul_of_nonneg_right hN1 hδ0.le
    have h3 : v * (ε / v) = ε := by
      field_simp
    linarith

/-- For `-1 ≤ t < 0` every `v ≥ 1` is approximated from below by values of `σ*_t`. -/
theorem zubSmall_dense {t : ℝ} (ht1 : -1 ≤ t) (ht0 : t < 0) {v : ℝ} (hv : 1 ≤ v) {ε : ℝ}
    (hε : 0 < ε) : ∃ n : ℕ, 0 < n ∧ unitarySigma t n ≤ v ∧ v < unitarySigma t n + ε := by
  obtain ⟨n, hn, h1, h2⟩ := zubSmall_dense_squarefree ht1 ht0 hv hε
  exact ⟨n, Nat.pos_of_ne_zero hn.ne_zero, h1, h2⟩

/-- For `-1 ≤ t < 0` the closure of the range of `σ*_t` is `[1, ∞)`. -/
theorem zubSmall_closure_eq_Ici {t : ℝ} (ht1 : -1 ≤ t) (ht0 : t < 0) :
    closure (posRange (unitarySigma t)) = Set.Ici 1 := by
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ isClosed_Ici
    rintro x ⟨n, hn, rfl⟩
    exact (unitarySigma_isMul t).one_le n hn
  · intro v hv
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n, hn, h1, h2⟩ := zubSmall_dense ht1 ht0 hv hε
    refine ⟨unitarySigma t n, ⟨n, hn, rfl⟩, ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

/-- For `-1 ≤ t < 0` the closure of the range of `σ*_t` is `[1, ∞)`, which is connected. -/
theorem unitary_numComponents_eq_one {t : ℝ} (ht1 : -1 ≤ t) (ht0 : t < 0) :
    numComponents (closure (posRange (unitarySigma t))) = 1 := by
  rw [zubSmall_closure_eq_Ici ht1 ht0]
  have h := (SweepComps.single (isClosed_Ici (a := (1 : ℝ))) isPreconnected_Ici
    nonempty_Ici).numComponents_eq
  simpa using h

end DivRanges
