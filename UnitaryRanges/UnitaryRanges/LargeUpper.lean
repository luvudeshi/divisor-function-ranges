/-
Large exponents: an explicit upper bound for the number of connected components of the closure
of the range of `σ*_{-r}`, valid for every `r > 1`; in particular this number is finite.

For `n ≥ 3042` the interval `(n, 2n]` contains more than `√(2n)` primes (`sqrt_lt_card_primes`; an
adaptation of the proof of Bertrand's postulate in Mathlib, as in `UnitaryRanges.Density`).  Hence,
if `P ≥ 3042` and `4^r ≤ 2P`, every prime `q > P` satisfies `q^(-r) ≤ ∑ q'^(-r)`, the sum being
over the primes `q'` in `(q, 2q]`, and the structure theorem applies with the primes `≤ P` as small
primes.  For a prime `p ≤ P` the local factors `1 + p^(-er)` with `p^e ≥ P'` (`P'` any prime `> P`)
are absorbed in the block of `1`, which gives `N*(-r) ≤ ∏_{p ≤ P} ⌈log_p P'⌉`
(`Nstar_le_prod_clog`).
-/
import UnitaryRanges.Main
import UnitaryRanges.ZubBasic

namespace DivRanges

open Set

/-! ### More than `√(2n)` primes in `(n, 2n]` -/

open Real in
/-- The real inequality behind `sqrt_lt_card_primes`; compare `Bertrand.real_main_inequality` and
`density_real_main_inequality`. -/
theorem sqrt_real_main_inequality {x : ℝ} (x_large : (3042 : ℝ) ≤ x) :
    x * (2 * x) ^ (2 * √(2 * x)) * 4 ^ (2 * x / 3) ≤ 4 ^ x := by
  let f : ℝ → ℝ := fun x =>
    log x + (2 : ℝ) • (√(2 * x) * log (2 * x)) - (log 4 / 3) • x
  have hf' : ∀ x, 0 < x → 0 < x * (2 * x) ^ (2 * √(2 * x)) / 4 ^ (x / 3) := fun x h =>
    div_pos (mul_pos h (rpow_pos_of_pos (mul_pos two_pos h) _)) (rpow_pos_of_pos four_pos _)
  have hf : ∀ x, 0 < x → f x = log (x * (2 * x) ^ (2 * √(2 * x)) / 4 ^ (x / 3)) := by
    intro x h5
    have h6 := mul_pos (zero_lt_two' ℝ) h5
    have h7 := rpow_pos_of_pos h6 (2 * √(2 * x))
    rw [log_div (mul_pos h5 h7).ne' (rpow_pos_of_pos four_pos _).ne', log_mul h5.ne' h7.ne',
      log_rpow h6, log_rpow zero_lt_four]
    simp only [f, smul_eq_mul]
    ring
  have h5 : 0 < x := lt_of_lt_of_le (by norm_num1) x_large
  rw [← div_le_one (rpow_pos_of_pos four_pos x), ← div_div_eq_mul_div, ← rpow_sub four_pos, ←
    mul_div 2 x, mul_div_left_comm, ← mul_one_sub, (by norm_num1 : (1 : ℝ) - 2 / 3 = 1 / 3),
    mul_one_div, ← log_nonpos_iff (hf' x h5).le, ← hf x h5]
  -- `f` is concave on `(1/2, ∞)`
  have hsub1 : Set.Ioi (0.5 : ℝ) ⊆
      ((2 : ℝ) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) ⁻¹' Set.Ioi (1 : ℝ) := by
    intro x hx
    simp only [Set.mem_Ioi, Set.mem_preimage, LinearMap.smul_apply,
      LinearMap.id_coe, id_eq, smul_eq_mul] at hx ⊢
    linarith
  have hc1 : ConcaveOn ℝ (Set.Ioi (0.5 : ℝ)) (fun x : ℝ => log x) :=
    strictConcaveOn_log_Ioi.concaveOn.subset (Set.Ioi_subset_Ioi (by norm_num)) (convex_Ioi 0.5)
  have hc2 : ConcaveOn ℝ (Set.Ioi (0.5 : ℝ)) (fun x : ℝ => √(2 * x) * log (2 * x)) :=
    (strictConcaveOn_sqrt_mul_log_Ioi.concaveOn.comp_linearMap
      ((2 : ℝ) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ))).subset hsub1 (convex_Ioi 0.5)
  have hc4 : ConcaveOn ℝ (Set.Ioi (0.5 : ℝ))
      (fun x : ℝ => (2 : ℝ) • (√(2 * x) * log (2 * x))) :=
    hc2.smul (by norm_num)
  have hc5 : ConvexOn ℝ (Set.Ioi (0.5 : ℝ)) (fun x : ℝ => (log 4 / 3) • x) :=
    (convexOn_id (convex_Ioi (0.5 : ℝ))).smul
      (div_nonneg (log_nonneg (by norm_num1)) (by norm_num1))
  have h : ConcaveOn ℝ (Set.Ioi 0.5) f := (hc1.add hc4).sub hc5
  -- two test points: `f 18 ≥ 0` and `f 3042 ≤ 0`
  suffices ∃ x1 x2, 0.5 < x1 ∧ x1 < x2 ∧ x2 ≤ x ∧ 0 ≤ f x1 ∧ f x2 ≤ 0 by
    obtain ⟨x1, x2, h1, h2, h0, h3, h4⟩ := this
    exact (h.right_le_of_le_left'' h1 ((h1.trans h2).trans_le h0) h2 h0 (h4.trans h3)).trans h4
  refine ⟨18, 3042, by norm_num1, by norm_num1, x_large, ?_, ?_⟩
  · have : √(2 * 18 : ℝ) = 6 := (sqrt_eq_iff_mul_self_eq_of_pos (by norm_num1)).mpr (by norm_num1)
    have e1 : ((2 : ℝ) * 6) = ((12 : ℕ) : ℝ) := by norm_num1
    have e2 : ((18 : ℝ) / 3) = ((6 : ℕ) : ℝ) := by norm_num1
    rw [hf _ (by norm_num1), log_nonneg_iff (hf' _ (by norm_num1)), this,
      one_le_div (rpow_pos_of_pos four_pos _), e1, e2, rpow_natCast, rpow_natCast]
    norm_num1
  · have : √(2 * 3042 : ℝ) = 78 :=
      (sqrt_eq_iff_mul_self_eq_of_pos (by norm_num1)).mpr (by norm_num1)
    have e1 : ((2 : ℝ) * 78) = ((156 : ℕ) : ℝ) := by norm_num1
    have e2 : ((3042 : ℝ) / 3) = ((1014 : ℕ) : ℝ) := by norm_num1
    -- (`norm_num` does not evaluate powers with exponents `> 256` directly)
    have e3 : (4 : ℝ) ^ (1014 : ℕ) = ((4 : ℝ) ^ (169 : ℕ)) ^ (6 : ℕ) := by rw [← pow_mul]
    rw [hf _ (by norm_num1), log_nonpos_iff (hf' _ (by norm_num1)).le, this,
        div_le_one (rpow_pos_of_pos four_pos _), e1, e2, rpow_natCast, rpow_natCast, e3]
    norm_num1

/-- The natural-number form of `sqrt_real_main_inequality`. -/
theorem sqrt_main_inequality {n : ℕ} (n_large : 3042 ≤ n) :
    n * (2 * n) ^ (2 * Nat.sqrt (2 * n)) * 4 ^ (2 * n / 3) ≤ 4 ^ n := by
  rw [← @Nat.cast_le ℝ]
  simp only [Nat.cast_mul, Nat.cast_pow, ← Real.rpow_natCast, Nat.cast_ofNat]
  refine _root_.trans ?_ (sqrt_real_main_inequality (mod_cast n_large))
  gcongr
  · have n2_pos : 0 < 2 * n := by positivity
    exact mod_cast n2_pos
  · exact mod_cast Real.nat_sqrt_le_real_sqrt
  · norm_num1
  · exact Nat.cast_div_le.trans (by norm_cast)

/-- For `n ≥ 3042` the interval `(n, 2n]` contains more than `√(2n)` primes. -/
theorem sqrt_lt_card_primes {n : ℕ} (hn : 3042 ≤ n) :
    Nat.sqrt (2 * n) < ((Finset.Ioc n (2 * n)).filter Nat.Prime).card := by
  by_contra hlt
  have hcard : ((Finset.Ioc n (2 * n)).filter Nat.Prime).card ≤ Nat.sqrt (2 * n) :=
    not_lt.mp hlt
  have h1 : 4 ^ n < n * n.centralBinom := Nat.four_pow_lt_mul_centralBinom n (by omega)
  have h2 := density_centralBinom_le n (by omega)
  have h3 := sqrt_main_inequality hn
  have h4 : (2 * n) ^ ((Finset.Ioc n (2 * n)).filter Nat.Prime).card ≤
      (2 * n) ^ Nat.sqrt (2 * n) :=
    Nat.pow_le_pow_right (by omega) hcard
  have h6 : (2 * n) ^ (2 * Nat.sqrt (2 * n)) =
      (2 * n) ^ Nat.sqrt (2 * n) * (2 * n) ^ Nat.sqrt (2 * n) := by
    rw [two_mul (Nat.sqrt (2 * n)), pow_add]
  have h5 : n * n.centralBinom ≤ 4 ^ n := by
    calc n * n.centralBinom
        ≤ n * ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) * (2 * n) ^ Nat.sqrt (2 * n)) := by
          gcongr
          exact h2.trans (Nat.mul_le_mul_left _ h4)
      _ = n * (2 * n) ^ (2 * Nat.sqrt (2 * n)) * 4 ^ (2 * n / 3) := by
          rw [h6]; ring
      _ ≤ 4 ^ n := h3
  exact absurd h5 (not_le.mpr h1)

/-! ### Large primes -/

/-- For `q ≥ 3042` and `4^r ≤ 2q`, the primes in `(q, 2q]` outweigh `q`:
`q^(-r) ≤ ∑_{q < q' ≤ 2q, q' prime} q'^(-r)`. -/
theorem rpow_le_sum_primes_Ioc {r : ℝ} (hr : 1 < r) {q : ℕ} (hq1 : 3042 ≤ q)
    (hq2 : (4 : ℝ) ^ r ≤ 2 * q) :
    (q : ℝ) ^ (-r) ≤ ∑ q' ∈ (Finset.Ioc q (2 * q)).filter Nat.Prime, (q' : ℝ) ^ (-r) := by
  have hqpos : (0 : ℝ) < q := by
    have : 0 < q := by omega
    exact_mod_cast this
  have hlt := sqrt_lt_card_primes hq1
  have h2r : (0 : ℝ) < (2 : ℝ) ^ r := Real.rpow_pos_of_pos (by norm_num) _
  have h4 : ((2 : ℝ) ^ r) ^ 2 = (4 : ℝ) ^ r := by
    rw [pow_two, ← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  have h5 : (2 : ℝ) ^ r ≤ √((2 * q : ℕ) : ℝ) := by
    rw [Real.le_sqrt' h2r, h4]
    push_cast
    exact hq2
  have h6 := Real.real_sqrt_lt_nat_sqrt_succ (a := 2 * q)
  have h7 : (Nat.sqrt (2 * q) : ℝ) + 1 ≤
      (((Finset.Ioc q (2 * q)).filter Nat.Prime).card : ℝ) := by exact_mod_cast hlt
  have hcard : (2 : ℝ) ^ r ≤ (((Finset.Ioc q (2 * q)).filter Nat.Prime).card : ℝ) := by
    linarith
  have hterm : ∀ q' ∈ (Finset.Ioc q (2 * q)).filter Nat.Prime,
      ((2 : ℝ) * q) ^ (-r) ≤ (q' : ℝ) ^ (-r) := by
    intro q' hq'
    rw [Finset.mem_filter, Finset.mem_Ioc] at hq'
    have hq'pos : (0 : ℝ) < q' := by
      have : 0 < q' := by omega
      exact_mod_cast this
    have hle : (q' : ℝ) ≤ 2 * q := by exact_mod_cast hq'.1.2
    exact Real.rpow_le_rpow_of_nonpos hq'pos hle (by linarith)
  have e : ((2 : ℝ) * q) ^ (-r) = ((2 : ℝ) ^ r)⁻¹ * (q : ℝ) ^ (-r) := by
    rw [Real.mul_rpow (by norm_num) hqpos.le, Real.rpow_neg (by norm_num)]
  have hnn : (0 : ℝ) ≤ ((2 : ℝ) ^ r)⁻¹ * (q : ℝ) ^ (-r) :=
    mul_nonneg (inv_nonneg.mpr h2r.le) (Real.rpow_nonneg hqpos.le _)
  calc (q : ℝ) ^ (-r) = (2 : ℝ) ^ r * (((2 : ℝ) ^ r)⁻¹ * (q : ℝ) ^ (-r)) := by
        rw [← mul_assoc, mul_inv_cancel₀ h2r.ne', one_mul]
    _ ≤ (((Finset.Ioc q (2 * q)).filter Nat.Prime).card : ℝ) *
          (((2 : ℝ) ^ r)⁻¹ * (q : ℝ) ^ (-r)) :=
        mul_le_mul_of_nonneg_right hcard hnn
    _ = ∑ _q' ∈ (Finset.Ioc q (2 * q)).filter Nat.Prime, ((2 : ℝ) * q) ^ (-r) := by
        rw [Finset.sum_const, nsmul_eq_mul, e]
    _ ≤ ∑ q' ∈ (Finset.Ioc q (2 * q)).filter Nat.Prime, (q' : ℝ) ^ (-r) :=
        Finset.sum_le_sum hterm

/-- If `q ≥ 3042` is a prime with `4^r ≤ 2q`, then the hypothesis of the structure theorem on large
primes holds at `q`. -/
theorem usig_largeOK_of_large {r : ℝ} (hr : 1 < r) {q : ℕ} (hq : q.Prime) (hq1 : 3042 ≤ q)
    (hq2 : (4 : ℝ) ^ r ≤ 2 * q) : LargeOK (unitarySigma (-r)) q := by
  refine usig_largeOK_of_sum hr hq ((Finset.Ioc q (2 * q)).filter Nat.Prime) ?_
    (rpow_le_sum_primes_Ioc hr hq1 hq2)
  intro q' hq'
  rw [Finset.mem_filter, Finset.mem_Ioc] at hq'
  exact ⟨hq'.2, hq'.1.1⟩

/-! ### Counting the intervals -/

theorem numComponents_biUnion_Icc_le (l : List (ℝ × ℝ)) (T : ℝ) :
    numComponents (⋃ xy ∈ l, Icc xy.1 (xy.2 * T)) ≤ l.length := by
  refine numComponents_le_of_cover (fun i : Fin l.length => Icc (l.get i).1 ((l.get i).2 * T))
    ?_ ?_ (fun i => isPreconnected_Icc)
  · intro i x hx
    exact Set.mem_iUnion₂.mpr ⟨l.get i, List.get_mem l i, hx⟩
  · intro x hx
    obtain ⟨xy, hxy, hx'⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨i, rfl⟩ := List.get_of_mem hxy
    exact ⟨i, hx'⟩

theorem flatR_length (opts : List (List (ℝ × ℝ))) :
    (flatR opts).length = (opts.map List.length).prod := by
  induction opts with
  | nil => simp [flatR]
  | cons os rest ih =>
    simp only [flatR, List.length_flatMap, List.length_map, List.map_cons, List.prod_cons,
      List.map_const', List.sum_replicate_nat, ih]
    ring

theorem uOptsR_length (c : ℝ) {A : ℕ} (hA : 1 ≤ A) : (uOptsR c A).length = A := by
  simp only [uOptsR, List.length_cons, List.length_map, List.length_range]
  omega

/-! ### The upper bound -/

/-- **Upper bound for `N*`.**  Let `r > 1`, let `P ≥ 3042` be an integer with `4^r ≤ 2P`, and let
`P'` be a prime greater than `P`.  Then `N*(-r) ≤ ∏_{p ≤ P} ⌈log_p P'⌉`. -/
theorem Nstar_le_prod_clog {r : ℝ} (hr : 1 < r) {P P' : ℕ} (hP : 3042 ≤ P)
    (hPr : (4 : ℝ) ^ r ≤ 2 * P) (hP' : P'.Prime) (hPP' : P < P') :
    Nstar (-r) ≤ ((∏ p ∈ Nat.primesLE P, Nat.clog p P' : ℕ) : ℕ∞) := by
  have hr0 : (0 : ℝ) < r := by linarith
  have hf := unitarySigma_isMul (-r)
  have hbd := usig_bdd hr
  have hsmall := usig_tail_small hr
  have hT1 : 1 ≤ tail (unitarySigma (-r)) P := one_le_tail hf hbd P
  -- the tail is at least `1 + P'^(-r)`
  have hT2 : 1 + (P' : ℝ) ^ (-r) ≤ tail (unitarySigma (-r)) P := by
    have := usig_one_add_sum_le_tail hr (k := P) {P'} (fun q hq => by
      rw [Finset.mem_singleton.mp hq]; exact ⟨hP', hPP'⟩)
    simpa using this
  have hmem : ∀ p, p ∈ (Nat.primesLE P).toList ↔ p ≤ P ∧ p.Prime := fun p => by
    rw [Finset.mem_toList, Nat.mem_primesLE]
  have hvalid : ∀ p ∈ (Nat.primesLE P).toList, OptsValid (unitarySigma (-r)) P p
      (uOptsR ((p : ℝ) ^ (-r)) (Nat.clog p P')) := by
    intro p hp
    obtain ⟨hpP, hpp⟩ := (hmem p).mp hp
    have hA : 1 ≤ Nat.clog p P' := Nat.clog_pos hpp.one_lt (by omega)
    refine uOpts_valid (uc_pos r hpp) (uc_lt_one hr0 hpp) (usig_pow_zero r p)
      (fun e he => usig_prime_pow r hpp he) hT1 hA ?_
    -- the merging condition: `p ^ clog ≥ P'`
    have hpow : ((p : ℝ) ^ (-r)) ^ Nat.clog p P' ≤ (P' : ℝ) ^ (-r) := by
      have h1 : P' ≤ p ^ Nat.clog p P' := Nat.le_pow_clog hpp.one_lt P'
      have h2 : ((p : ℝ) ^ (-r)) ^ Nat.clog p P' = ((p : ℝ) ^ Nat.clog p P') ^ (-r) := by
        rw [← Real.rpow_mul_natCast (Nat.cast_nonneg p), ← Real.rpow_natCast_mul (Nat.cast_nonneg p),
          mul_comm]
      have h3 : (P' : ℝ) ≤ (p : ℝ) ^ Nat.clog p P' := by exact_mod_cast h1
      rw [h2]
      exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hP'.pos) h3 (by linarith)
    have hc1 : 0 ≤ ((p : ℝ) ^ (-r)) ^ (Nat.clog p P' + 1) :=
      pow_nonneg (uc_pos r hpp).le _
    calc 1 + ((p : ℝ) ^ (-r)) ^ Nat.clog p P' ≤ 1 + (P' : ℝ) ^ (-r) := by linarith
      _ ≤ tail (unitarySigma (-r)) P := hT2
      _ ≤ (1 + ((p : ℝ) ^ (-r)) ^ (Nat.clog p P' + 1)) * tail (unitarySigma (-r)) P :=
          le_mul_of_one_le_left (by linarith) (by linarith)
  have hopts : List.Forall₂ (OptsValid (unitarySigma (-r)) P) (Nat.primesLE P).toList
      ((Nat.primesLE P).toList.map fun p : ℕ => uOptsR ((p : ℝ) ^ (-r)) (Nat.clog p P')) := by
    rw [List.forall₂_map_right_iff, List.forall₂_same]
    exact hvalid
  have hnd : (Nat.primesLE P).toList.Nodup := Finset.nodup_toList _
  have hps : ∀ p ∈ (Nat.primesLE P).toList, p.Prime ∧ p ≤ P :=
    fun p hp => ⟨((hmem p).mp hp).2, ((hmem p).mp hp).1⟩
  have hall : ∀ p : ℕ, p.Prime → p ≤ P → p ∈ (Nat.primesLE P).toList :=
    fun p hp hle => (hmem p).mpr ⟨hle, hp⟩
  have hlarge : ∀ q : ℕ, q.Prime → P < q → LargeOK (unitarySigma (-r)) q := by
    intro q hq hPq
    refine usig_largeOK_of_large hr hq (by omega) ?_
    have : (P : ℝ) ≤ q := by exact_mod_cast hPq.le
    linarith
  have hcl := closure_posRange_eq hf hbd hnd hps hall hopts hlarge hsmall
  have hlen : ((Nat.primesLE P).toList.map
      (List.length ∘ fun p : ℕ => uOptsR ((p : ℝ) ^ (-r)) (Nat.clog p P'))) =
      (Nat.primesLE P).toList.map (fun p => Nat.clog p P') := by
    refine List.map_congr_left fun p hp => ?_
    obtain ⟨hpP, hpp⟩ := (hmem p).mp hp
    exact uOptsR_length _ (Nat.clog_pos hpp.one_lt (by omega))
  unfold Nstar
  rw [hcl]
  refine (numComponents_biUnion_Icc_le _ _).trans ?_
  rw [flatR_length, List.map_map, hlen, Finset.prod_map_toList]

/-- **Finiteness.**  `N*(-r)` is finite for every `r > 1`. -/
theorem Nstar_lt_top {r : ℝ} (hr : 1 < r) : Nstar (-r) < ⊤ := by
  obtain ⟨P', hP'ge, hP'⟩ := Nat.exists_infinite_primes (max 3042 ⌈(4 : ℝ) ^ r⌉₊ + 1)
  have h1 : (4 : ℝ) ^ r ≤ ((max 3042 ⌈(4 : ℝ) ^ r⌉₊ : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 3042 ⌈(4 : ℝ) ^ r⌉₊)
  have h2 : (0 : ℝ) ≤ ((max 3042 ⌈(4 : ℝ) ^ r⌉₊ : ℕ) : ℝ) := Nat.cast_nonneg _
  exact lt_of_le_of_lt
    (Nstar_le_prod_clog hr (P := max 3042 ⌈(4 : ℝ) ^ r⌉₊) (le_max_left _ _) (by linarith) hP'
      (by omega))
    (ENat.natCast_lt_top _)

/-- `N*(-r)` is a natural number for every `r > 1`. -/
theorem exists_Nstar_eq {r : ℝ} (hr : 1 < r) : ∃ k : ℕ, Nstar (-r) = k := by
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (Nstar_lt_top hr).ne
  exact ⟨k, hk.symm⟩

end DivRanges
