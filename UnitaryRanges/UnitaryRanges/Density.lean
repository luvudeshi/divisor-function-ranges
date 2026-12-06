/-
Large primes are never "mighty" for exponents `r ≤ 108/25`: for every prime `q ≥ 23` there are
finitely many larger primes `q'` with `∑ (q/q')^r ≥ 1`.
-/
import UnitaryRanges.Numeric
import UnitaryRanges.DensityData

namespace DivRanges

/-! ### Twenty primes in `(n, 2n]`

An adaptation of Mathlib's proof of Bertrand's postulate (`Mathlib.NumberTheory.Bertrand`):
the primes in `(n, 2n]` contribute at most `(2n) ^ (number of such primes)` to the central
binomial coefficient, and `n * (2n) ^ (√(2n) + 19) * 4 ^ (2n/3) ≤ 4 ^ n` for `n ≥ 1152`. -/

open Real in
/-- The real inequality behind `twenty_primes`; compare `Bertrand.real_main_inequality`, which is
the same statement without the `+ 19` (for `512 ≤ x`). -/
theorem density_real_main_inequality {x : ℝ} (x_large : (1152 : ℝ) ≤ x) :
    x * (2 * x) ^ (√(2 * x) + 19) * 4 ^ (2 * x / 3) ≤ 4 ^ x := by
  let f : ℝ → ℝ := fun x =>
    log x + (√(2 * x) * log (2 * x) + (19 : ℝ) • log (2 * x)) - (log 4 / 3) • x
  have hf' : ∀ x, 0 < x → 0 < x * (2 * x) ^ (√(2 * x) + 19) / 4 ^ (x / 3) := fun x h =>
    div_pos (mul_pos h (rpow_pos_of_pos (mul_pos two_pos h) _)) (rpow_pos_of_pos four_pos _)
  have hf : ∀ x, 0 < x → f x = log (x * (2 * x) ^ (√(2 * x) + 19) / 4 ^ (x / 3)) := by
    intro x h5
    have h6 := mul_pos (zero_lt_two' ℝ) h5
    have h7 := rpow_pos_of_pos h6 (√(2 * x) + 19)
    rw [log_div (mul_pos h5 h7).ne' (rpow_pos_of_pos four_pos _).ne', log_mul h5.ne' h7.ne',
      log_rpow h6, log_rpow zero_lt_four]
    simp only [f, smul_eq_mul]
    ring
  have h5 : 0 < x := lt_of_lt_of_le (by norm_num1) x_large
  rw [← div_le_one (rpow_pos_of_pos four_pos x), ← div_div_eq_mul_div, ← rpow_sub four_pos, ←
    mul_div 2 x, mul_div_left_comm, ← mul_one_sub, (by norm_num1 : (1 : ℝ) - 2 / 3 = 1 / 3),
    mul_one_div, ← log_nonpos_iff (hf' x h5).le, ← hf x h5]
  -- `f` is concave on `(1/2, ∞)`
  have hsub : Set.Ioi (0.5 : ℝ) ⊆
      ((2 : ℝ) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) ⁻¹' Set.Ioi (0 : ℝ) := by
    intro x hx
    simp only [Set.mem_Ioi, Set.mem_preimage, LinearMap.smul_apply,
      LinearMap.id_coe, id_eq, smul_eq_mul] at hx ⊢
    linarith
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
  have hc3 : ConcaveOn ℝ (Set.Ioi (0.5 : ℝ)) (fun x : ℝ => log (2 * x)) :=
    (strictConcaveOn_log_Ioi.concaveOn.comp_linearMap
      ((2 : ℝ) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ))).subset hsub (convex_Ioi 0.5)
  have hc4 : ConcaveOn ℝ (Set.Ioi (0.5 : ℝ)) (fun x : ℝ => (19 : ℝ) • log (2 * x)) :=
    hc3.smul (by norm_num)
  have hc5 : ConvexOn ℝ (Set.Ioi (0.5 : ℝ)) (fun x : ℝ => (log 4 / 3) • x) :=
    (convexOn_id (convex_Ioi (0.5 : ℝ))).smul
      (div_nonneg (log_nonneg (by norm_num1)) (by norm_num1))
  have h : ConcaveOn ℝ (Set.Ioi 0.5) f := (hc1.add (hc2.add hc4)).sub hc5
  -- two test points: `f 18 ≥ 0` and `f 1152 ≤ 0`
  suffices ∃ x1 x2, 0.5 < x1 ∧ x1 < x2 ∧ x2 ≤ x ∧ 0 ≤ f x1 ∧ f x2 ≤ 0 by
    obtain ⟨x1, x2, h1, h2, h0, h3, h4⟩ := this
    exact (h.right_le_of_le_left'' h1 ((h1.trans h2).trans_le h0) h2 h0 (h4.trans h3)).trans h4
  refine ⟨18, 1152, by norm_num1, by norm_num1, x_large, ?_, ?_⟩
  · have : √(2 * 18 : ℝ) = 6 := (sqrt_eq_iff_mul_self_eq_of_pos (by norm_num1)).mpr (by norm_num1)
    have e1 : ((6 : ℝ) + 19) = ((25 : ℕ) : ℝ) := by norm_num1
    have e2 : ((18 : ℝ) / 3) = ((6 : ℕ) : ℝ) := by norm_num1
    rw [hf _ (by norm_num1), log_nonneg_iff (hf' _ (by norm_num1)), this,
      one_le_div (rpow_pos_of_pos four_pos _), e1, e2, rpow_natCast, rpow_natCast]
    norm_num1
  · have : √(2 * 1152 : ℝ) = 48 :=
      (sqrt_eq_iff_mul_self_eq_of_pos (by norm_num1)).mpr (by norm_num1)
    have e1 : ((48 : ℝ) + 19) = ((67 : ℕ) : ℝ) := by norm_num1
    have e2 : ((1152 : ℝ) / 3) = ((384 : ℕ) : ℝ) := by norm_num1
    -- (`norm_num` does not evaluate powers with exponents `> 256` directly)
    have e3 : (4 : ℝ) ^ (384 : ℕ) = ((4 : ℝ) ^ (128 : ℕ)) ^ (3 : ℕ) := by rw [← pow_mul]
    rw [hf _ (by norm_num1), log_nonpos_iff (hf' _ (by norm_num1)).le, this,
        div_le_one (rpow_pos_of_pos four_pos _), e1, e2, rpow_natCast, rpow_natCast, e3]
    norm_num1

/-- The natural-number form of `density_real_main_inequality`; compare
`bertrand_main_inequality`. -/
theorem density_main_inequality {n : ℕ} (n_large : 1152 ≤ n) :
    n * (2 * n) ^ (Nat.sqrt (2 * n) + 19) * 4 ^ (2 * n / 3) ≤ 4 ^ n := by
  rw [← @Nat.cast_le ℝ]
  simp only [Nat.cast_mul, Nat.cast_pow, ← Real.rpow_natCast, Nat.cast_ofNat, Nat.cast_add]
  refine _root_.trans ?_ (density_real_main_inequality (mod_cast n_large))
  gcongr
  · have n2_pos : 0 < 2 * n := by positivity
    exact mod_cast n2_pos
  · exact mod_cast Real.nat_sqrt_le_real_sqrt
  · norm_num1
  · exact Nat.cast_div_le.trans (by norm_cast)

open Nat in
/-- A variant of `centralBinom_le_of_no_bertrand_prime` which keeps track of the primes in
`(n, 2n]`: each of them contributes a factor at most `2 * n`. -/
theorem density_centralBinom_le (n : ℕ) (n_large : 2 < n) :
    centralBinom n ≤ (2 * n) ^ sqrt (2 * n) * 4 ^ (2 * n / 3) *
      (2 * n) ^ ((Finset.Ioc n (2 * n)).filter Nat.Prime).card := by
  have n_pos : 0 < n := (Nat.zero_le _).trans_lt n_large
  have n2_pos : 1 ≤ 2 * n := mul_pos (zero_lt_two' ℕ) n_pos
  let T := (Finset.Ioc n (2 * n)).filter Nat.Prime
  let S := {p ∈ Finset.range (2 * n / 3 + 1) | Nat.Prime p}
  let f x := x ^ n.centralBinom.factorization x
  have hdisj : Disjoint (Finset.range (2 * n / 3 + 1)) T := by
    rw [Finset.disjoint_left]
    intro x hx hxT
    have h1 := Finset.mem_range.mp hx
    have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hxT).1).1
    omega
  -- only the numbers `≤ 2n/3` and the primes in `(n, 2n]` contribute
  have hsplit : centralBinom n = (∏ x ∈ Finset.range (2 * n / 3 + 1), f x) * ∏ x ∈ T, f x := by
    rw [← Finset.prod_union hdisj]
    refine (Eq.trans ?_ n.prod_pow_factorization_centralBinom).symm
    apply Finset.prod_subset
    · intro x hx
      rcases Finset.mem_union.mp hx with h | h
      · have h1 := Finset.mem_range.mp h
        exact Finset.mem_range.mpr (by omega)
      · have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h).1).2
        exact Finset.mem_range.mpr (by omega)
    · intro x hx hx'
      rw [Finset.mem_range] at hx
      rw [Finset.mem_union, not_or, Finset.mem_range, Finset.mem_filter, Finset.mem_Ioc] at hx'
      obtain ⟨h1, h2⟩ := hx'
      dsimp only [f]
      by_cases hp : x.Prime
      · have hxn : x ≤ n := by
          by_contra hlt
          exact h2 ⟨⟨by omega, by omega⟩, hp⟩
        have h2x : 2 * n < 3 * x := by omega
        rw [factorization_centralBinom_of_two_mul_self_lt_three_mul n_large hxn h2x, Nat.pow_zero]
      · rw [factorization_eq_zero_of_not_prime n.centralBinom hp, Nat.pow_zero]
  have : ∏ x ∈ S, f x = ∏ x ∈ Finset.range (2 * n / 3 + 1), f x := by
    refine Finset.prod_filter_of_ne fun p _ h => ?_
    contrapose h; dsimp only [f]
    rw [factorization_eq_zero_of_not_prime n.centralBinom h, _root_.pow_zero]
  rw [hsplit, ← this, ← Finset.prod_filter_mul_prod_filter_not S (· ≤ sqrt (2 * n))]
  apply mul_le_mul'
  · apply mul_le_mul'
    · refine (Finset.prod_le_prod fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
      · exact pow_factorization_choose_le (mul_pos two_pos n_pos)
      have : (Finset.Icc 1 (sqrt (2 * n))).card = sqrt (2 * n) := by
        rw [card_Icc, Nat.add_sub_cancel]
      rw [Finset.prod_const]
      refine pow_right_mono₀ n2_pos ((Finset.card_le_card fun x hx => ?_).trans this.le)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.1 h1).2.one_lt.le, h2⟩
    · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
      refine (Finset.prod_le_prod fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
        refine (pow_right_mono₀ (Finset.mem_filter.1 h1).2.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (sqrt_lt'.mp <| not_le.1 h2)
      refine Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _) ?_
      exact fun p hp _ => (Finset.mem_filter.1 hp).2.one_lt.le
  · refine (Finset.prod_le_prod fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
    · exact pow_factorization_choose_le (mul_pos two_pos n_pos)
    rw [Finset.prod_const]

/-- At least 20 primes in `(n, 2n]` for `n ≥ 1152` (a quantitative form of Bertrand's postulate,
proved by Erdős's central binomial coefficient argument). -/
theorem twenty_primes {n : ℕ} (hn : 1152 ≤ n) :
    20 ≤ ((Finset.Ioc n (2 * n)).filter Nat.Prime).card := by
  by_contra hlt
  have hcard : ((Finset.Ioc n (2 * n)).filter Nat.Prime).card ≤ 19 := by omega
  have h1 : 4 ^ n < n * n.centralBinom := Nat.four_pow_lt_mul_centralBinom n (by omega)
  have h2 := density_centralBinom_le n (by omega)
  have h3 := density_main_inequality hn
  have h4 : (2 * n) ^ ((Finset.Ioc n (2 * n)).filter Nat.Prime).card ≤ (2 * n) ^ 19 :=
    Nat.pow_le_pow_right (by omega) hcard
  have h5 : n * n.centralBinom ≤ 4 ^ n := by
    calc n * n.centralBinom
        ≤ n * ((2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) * (2 * n) ^ 19) := by
          gcongr
          exact h2.trans (Nat.mul_le_mul_left _ h4)
      _ = n * (2 * n) ^ (Nat.sqrt (2 * n) + 19) * 4 ^ (2 * n / 3) := by
          rw [pow_add]; ring
      _ ≤ 4 ^ n := h3
  omega

/-! ### The certified table for the primes `23 ≤ q < 1152` -/

/-- Boolean check on a table: every entry `(q, L)` with `q < B` satisfies `L + 1 ≤ ∑ L'`, the sum
over all entries `(q', L')` of the table with `q < q'`. -/
def denSufOK (B : ℕ) (tbl : List (ℕ × ℕ)) : Bool :=
  tbl.all fun x => decide (B ≤ x.1) ||
    decide (x.2 + 1 ≤ ((tbl.filter fun y => decide (x.1 < y.1)).map Prod.snd).sum)

theorem denSufOK_sound {B : ℕ} {tbl : List (ℕ × ℕ)} (h : denSufOK B tbl = true) {q L : ℕ}
    (hmem : (q, L) ∈ tbl) (hq : q < B) :
    L + 1 ≤ ((tbl.filter fun y => decide (q < y.1)).map Prod.snd).sum := by
  have h1 := List.all_eq_true.mp h (q, L) hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
  rcases h1 with h1 | h1
  · omega
  · exact h1

/-- `denTbl` lists exactly the primes in `[23, 1400]`, with certified values
`⌊10^20 * q^(-108/25)⌋`. -/
theorem denTbl_tblOK : tblOK 108 25 denS 22 1400 38 denTbl = true := by decide +kernel

/-- For every entry `(q, L)` of `denTbl` with `q < 1152`, the later entries have `∑ L' ≥ L + 1`. -/
theorem denTbl_sufOK : denSufOK 1152 denTbl = true := by decide +kernel

/-- Summing lower bounds `L ≤ S * g q` over a table. -/
theorem density_list_sum_le {S : ℝ} (g : ℕ → ℝ) (l : List (ℕ × ℕ))
    (h : ∀ x ∈ l, (x.2 : ℝ) ≤ S * g x.1) :
    (((l.map Prod.snd).sum : ℕ) : ℝ) ≤ S * ((l.map Prod.fst).map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, mul_add]
    exact add_le_add (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- The table case: for a prime `23 ≤ q < 1152`, the primes `q < q' ≤ 1400` satisfy
`q^(-108/25) ≤ ∑ q'^(-108/25)`. -/
theorem density_small {q : ℕ} (hq : q.Prime) (h23 : 23 ≤ q) (hlt : q < 1152) :
    ∃ F : Finset ℕ, (∀ q' ∈ F, q'.Prime ∧ q < q') ∧
      (q : ℝ) ^ (-((108 : ℝ) / 25)) ≤ ∑ q' ∈ F, (q' : ℝ) ^ (-((108 : ℝ) / 25)) := by
  obtain ⟨hnd, hmem, hval⟩ := tblOK_sound (by norm_num) denTbl_tblOK
  simp only [Nat.cast_ofNat] at hval
  have hqmem : q ∈ denTbl.map Prod.fst := (hmem q).mpr ⟨hq, by omega, by omega⟩
  obtain ⟨⟨q0, L⟩, hx, rfl⟩ := List.mem_map.mp hqmem
  have hsuf := denSufOK_sound denTbl_sufOK hx hlt
  have hfil : ∀ y ∈ denTbl.filter fun y => decide (q0 < y.1), y ∈ denTbl ∧ q0 < y.1 := by
    intro y hy
    have hy' := List.mem_filter.mp hy
    exact ⟨hy'.1, by simpa using hy'.2⟩
  have hSpos : (0 : ℝ) < (denS : ℝ) := by
    have : 0 < denS := by decide
    exact_mod_cast this
  refine ⟨((denTbl.filter fun y => decide (q0 < y.1)).map Prod.fst).toFinset, ?_, ?_⟩
  · intro q' hq'
    rw [List.mem_toFinset, List.mem_map] at hq'
    obtain ⟨y, hy, rfl⟩ := hq'
    obtain ⟨hy1, hy2⟩ := hfil y hy
    exact ⟨((hmem y.1).mp (List.mem_map_of_mem hy1)).1, hy2⟩
  · have hnd' : ((denTbl.filter fun y => decide (q0 < y.1)).map Prod.fst).Nodup :=
      hnd.sublist (List.filter_sublist.map _)
    rw [List.sum_toFinset _ hnd']
    -- `S * q^(-s) ≤ L + 1 ≤ ∑ L' ≤ S * ∑ q'^(-s)`
    have h1 : (denS : ℝ) * (q0 : ℝ) ^ (-((108 : ℝ) / 25)) ≤ (L : ℝ) + 1 := (hval (q0, L) hx).2
    have h2 : (L : ℝ) + 1 ≤
        (((denTbl.filter fun y => decide (q0 < y.1)).map Prod.snd).sum : ℕ) := by
      exact_mod_cast hsuf
    have h3 := density_list_sum_le (S := (denS : ℝ))
      (fun m : ℕ => (m : ℝ) ^ (-((108 : ℝ) / 25)))
      (denTbl.filter fun y => decide (q0 < y.1)) (fun x hx' => (hval x (hfil x hx').1).1)
    exact le_of_mul_le_mul_left (h1.trans (h2.trans h3)) hSpos

/-! ### The density statements -/

/-- `2 ^ (108/25) ≤ 20`, in the form `1/20 ≤ (1/2) ^ (108/25)`. -/
theorem density_half_rpow : (1 : ℝ) / 20 ≤ ((1 : ℝ) / 2) ^ ((108 : ℝ) / 25) := by
  have h0 : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ ((108 : ℝ) / 25) := Real.rpow_nonneg (by norm_num) _
  have h1 : (((1 : ℝ) / 2) ^ ((108 : ℝ) / 25)) ^ (25 : ℕ) = ((1 : ℝ) / 2) ^ (108 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
    norm_num
  have h2 : ((1 : ℝ) / 20) ^ (25 : ℕ) ≤ (((1 : ℝ) / 2) ^ ((108 : ℝ) / 25)) ^ (25 : ℕ) := by
    rw [h1]; norm_num
  exact (pow_le_pow_iff_left₀ (by norm_num) h0 (by norm_num)).mp h2

/-- `∑ (q/q')^s = q^s * ∑ q'^(-s)`. -/
theorem density_sum_div_rpow (q : ℕ) (F : Finset ℕ) (s : ℝ) :
    ∑ q' ∈ F, ((q : ℝ) / q') ^ s = (q : ℝ) ^ s * ∑ q' ∈ F, (q' : ℝ) ^ (-s) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q' _ => ?_
  rw [Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), Real.rpow_neg (Nat.cast_nonneg _),
    div_eq_mul_inv]

theorem density_108_25 {q : ℕ} (hq : q.Prime) (h23 : 23 ≤ q) :
    ∃ F : Finset ℕ, (∀ q' ∈ F, q'.Prime ∧ q < q') ∧
      1 ≤ ∑ q' ∈ F, ((q : ℝ) / q') ^ ((108 : ℝ) / 25) := by
  have hqpos : (0 : ℝ) < q := by
    have : 0 < q := by omega
    exact_mod_cast this
  rcases lt_or_ge q 1152 with hlt | hge
  · -- the certified table
    obtain ⟨F, hF, hsum⟩ := density_small hq h23 hlt
    refine ⟨F, hF, ?_⟩
    rw [density_sum_div_rpow]
    calc (1 : ℝ) = (q : ℝ) ^ ((108 : ℝ) / 25) * (q : ℝ) ^ (-((108 : ℝ) / 25)) := by
          rw [← Real.rpow_add hqpos, add_neg_cancel, Real.rpow_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hqpos.le _)
  · -- at least 20 primes in `(q, 2q]`, each contributing at least `2^(-108/25) ≥ 1/20`
    refine ⟨(Finset.Ioc q (2 * q)).filter Nat.Prime, ?_, ?_⟩
    · intro q' hq'
      rw [Finset.mem_filter, Finset.mem_Ioc] at hq'
      exact ⟨hq'.2, hq'.1.1⟩
    · have hcard := twenty_primes hge
      have hterm : ∀ q' ∈ (Finset.Ioc q (2 * q)).filter Nat.Prime,
          (1 : ℝ) / 20 ≤ ((q : ℝ) / q') ^ ((108 : ℝ) / 25) := by
        intro q' hq'
        rw [Finset.mem_filter, Finset.mem_Ioc] at hq'
        have hq'pos : (0 : ℝ) < q' := by
          have : 0 < q' := by omega
          exact_mod_cast this
        have h1 : (1 : ℝ) / 2 ≤ (q : ℝ) / q' := by
          rw [div_le_div_iff₀ (by norm_num) hq'pos]
          have : q' ≤ 2 * q := hq'.1.2
          have : (q' : ℝ) ≤ 2 * q := by exact_mod_cast this
          linarith
        exact density_half_rpow.trans (Real.rpow_le_rpow (by norm_num) h1 (by norm_num))
      have hc : (20 : ℝ) ≤ (((Finset.Ioc q (2 * q)).filter Nat.Prime).card : ℝ) := by
        exact_mod_cast hcard
      calc (1 : ℝ) ≤ (((Finset.Ioc q (2 * q)).filter Nat.Prime).card : ℝ) * ((1 : ℝ) / 20) := by
            linarith
        _ = ∑ _q' ∈ (Finset.Ioc q (2 * q)).filter Nat.Prime, (1 : ℝ) / 20 := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum hterm

/-- The form used by the structure theorem. -/
theorem density {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 108 / 25) {q : ℕ} (hq : q.Prime) (h23 : 23 ≤ q) :
    ∃ F : Finset ℕ, (∀ q' ∈ F, q'.Prime ∧ q < q') ∧
      (q : ℝ) ^ (-r) ≤ ∑ q' ∈ F, (q' : ℝ) ^ (-r) := by
  have _ := hr0 -- (not needed: only `r ≤ 108/25` is used)
  obtain ⟨F, hF, hsum⟩ := density_108_25 hq h23
  refine ⟨F, hF, ?_⟩
  have hqpos : (0 : ℝ) < q := by
    have : 0 < q := by omega
    exact_mod_cast this
  -- `(q/q')^(108/25) ≤ (q/q')^r` because `0 < q/q' ≤ 1`
  have h1 : (1 : ℝ) ≤ ∑ q' ∈ F, ((q : ℝ) / q') ^ r := by
    refine hsum.trans (Finset.sum_le_sum fun q' hq' => ?_)
    have hlt : q < q' := (hF q' hq').2
    have hq'pos : (0 : ℝ) < q' := by
      have : 0 < q' := by omega
      exact_mod_cast this
    have hle : (q : ℝ) ≤ q' := by exact_mod_cast hlt.le
    exact Real.rpow_le_rpow_of_exponent_ge (div_pos hqpos hq'pos) ((div_le_one hq'pos).mpr hle) hr
  rw [density_sum_div_rpow] at h1
  have hqr : 0 < (q : ℝ) ^ r := Real.rpow_pos_of_pos hqpos r
  rw [Real.rpow_neg hqpos.le, inv_le_iff_one_le_mul₀' hqr]
  exact h1

end DivRanges
