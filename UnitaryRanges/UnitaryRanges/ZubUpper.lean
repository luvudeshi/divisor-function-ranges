/-
An upper bound for the number of components of the closure of the range of `σ*_{-r}` when the
prime `5` is not mighty: for `1 < r ≤ 7/3`, if `1 + 5^(-r) ≤ (1 + 25^(-r)) * T_5`, then the
structure theorem applies with the small primes `2` and `3` only, the closure is a union of four
intervals, and two of them overlap.  Hence there are at most three components.
-/
import UnitaryRanges.ZubBasic

namespace DivRanges

open Set

/-! ### Numeric lemmas at the exponent `7/3` -/

/-- If `ℓ ≤ (a/b)^(7/3)` (certified by `ℓ^3 * b^7 ≤ a^7`), `0 < a ≤ b` and `r ≤ 7/3`, then
`ℓ * a^(-r) ≤ b^(-r)`, i.e. `ℓ ≤ (a/b)^r`. -/
theorem zubUpper_ratio {r : ℝ} (hr : r ≤ 7 / 3) {a b ℓ : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hℓ : 0 ≤ ℓ) (h : ℓ ^ 3 * b ^ 7 ≤ a ^ 7) : ℓ * a ^ (-r) ≤ b ^ (-r) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hx0 : 0 < a / b := div_pos ha hb
  have hx1 : a / b ≤ 1 := (div_le_one hb).mpr hab
  -- `ℓ ≤ (a/b)^(7/3)`, because `ℓ^3 ≤ (a/b)^7 = ((a/b)^(7/3))^3`
  have h1 : ℓ ≤ (a / b) ^ ((7 : ℝ) / 3) := by
    have h0 : (0 : ℝ) ≤ (a / b) ^ ((7 : ℝ) / 3) := Real.rpow_nonneg hx0.le _
    have h1 : ((a / b) ^ ((7 : ℝ) / 3)) ^ (3 : ℕ) = (a / b) ^ (7 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_natCast]
      norm_num
    have h2 : ℓ ^ (3 : ℕ) ≤ ((a / b) ^ ((7 : ℝ) / 3)) ^ (3 : ℕ) := by
      rw [h1, div_pow, le_div_iff₀ (by positivity)]
      exact h
    exact (pow_le_pow_iff_left₀ hℓ h0 (by norm_num)).mp h2
  -- `(a/b)^(7/3) ≤ (a/b)^r`, because `0 < a/b ≤ 1`
  have h2 : (a / b) ^ ((7 : ℝ) / 3) ≤ (a / b) ^ r :=
    Real.rpow_le_rpow_of_exponent_ge hx0 hx1 hr
  have h3 : b ^ (-r) = (a / b) ^ r * a ^ (-r) := by
    rw [Real.div_rpow ha.le hb.le, Real.rpow_neg ha.le, Real.rpow_neg hb.le]
    have hap := Real.rpow_pos_of_pos ha r
    have hbp := Real.rpow_pos_of_pos hb r
    field_simp
  rw [h3]
  exact mul_le_mul_of_nonneg_right (h1.trans h2) (Real.rpow_nonneg ha.le _)

/-- `1 ≤ (1/2)^r + (4/5)^r + (4/7)^r` for `r ≤ 7/3`, in the form
`4^(-r) ≤ 8^(-r) + 5^(-r) + 7^(-r)`.  (At `r = 7/3` the three terms are `0.1984…`, `0.5941…`
and `0.2709…`.) -/
theorem zubUpper_num_two {r : ℝ} (hr : r ≤ 7 / 3) :
    (4 : ℝ) ^ (-r) ≤ (8 : ℝ) ^ (-r) + (5 : ℝ) ^ (-r) + (7 : ℝ) ^ (-r) := by
  have h8 := zubUpper_ratio hr (a := 4) (b := 8) (ℓ := 0.198) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h5 := zubUpper_ratio hr (a := 4) (b := 5) (ℓ := 0.594) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h7 := zubUpper_ratio hr (a := 4) (b := 7) (ℓ := 0.27) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hpos : 0 < (4 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  linarith

/-- `1 ≤ (3/4)^r + (1/3)^r + (3/5)^r + (3/7)^r + (3/11)^r` for `r ≤ 7/3`, in the form
`3^(-r) ≤ 4^(-r) + 9^(-r) + 5^(-r) + 7^(-r) + 11^(-r)`.  (At `r = 7/3` the five terms are
`0.5110…`, `0.0770…`, `0.3036…`, `0.1384…` and `0.0482…`.) -/
theorem zubUpper_num_three {r : ℝ} (hr : r ≤ 7 / 3) :
    (3 : ℝ) ^ (-r) ≤
      (4 : ℝ) ^ (-r) + (9 : ℝ) ^ (-r) + (5 : ℝ) ^ (-r) + (7 : ℝ) ^ (-r) + (11 : ℝ) ^ (-r) := by
  have h4 := zubUpper_ratio hr (a := 3) (b := 4) (ℓ := 0.511) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h9 := zubUpper_ratio hr (a := 3) (b := 9) (ℓ := 0.077) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h5 := zubUpper_ratio hr (a := 3) (b := 5) (ℓ := 0.303) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h7 := zubUpper_ratio hr (a := 3) (b := 7) (ℓ := 0.138) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h11 := zubUpper_ratio hr (a := 3) (b := 11) (ℓ := 0.048) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hpos : 0 < (3 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  linarith

/-- `9^(-r) ≤ 5^(-r)` for `r ≥ 0`. -/
theorem zubUpper_num_nine {r : ℝ} (hr : 0 ≤ r) : (9 : ℝ) ^ (-r) ≤ (5 : ℝ) ^ (-r) := by
  rw [Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num)]
  exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) r)
    (Real.rpow_le_rpow (by norm_num) (by norm_num) hr)

/-! ### A lower bound for the tail at `3` and the three key inequalities -/

/-- `1 + 5^(-r) + 7^(-r) + 11^(-r) ≤ T_3`. -/
theorem zubUpper_tail_three {r : ℝ} (hr : 1 < r) :
    1 + (5 : ℝ) ^ (-r) + (7 : ℝ) ^ (-r) + (11 : ℝ) ^ (-r) ≤ tail (unitarySigma (-r)) 3 := by
  have h := usig_one_add_sum_le_tail hr (k := 3) ({5, 7, 11} : Finset ℕ) (by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> norm_num)
  have e : ∑ q ∈ ({5, 7, 11} : Finset ℕ), (q : ℝ) ^ (-r) =
      (5 : ℝ) ^ (-r) + (7 : ℝ) ^ (-r) + (11 : ℝ) ^ (-r) := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    push_cast
    ring
  rw [e] at h
  linarith

/-- The merge condition for the prime `2` (with `A = 2`): `1 + 4^(-r) ≤ (1 + 8^(-r)) * T_3`. -/
theorem zubUpper_merge_two {r : ℝ} (hr1 : 1 < r) (hr : r ≤ 7 / 3) :
    1 + ((2 : ℝ) ^ (-r)) ^ 2 ≤
      (1 + ((2 : ℝ) ^ (-r)) ^ (2 + 1)) * tail (unitarySigma (-r)) 3 := by
  have hT := zubUpper_tail_three hr1
  have h := zubUpper_num_two hr
  have e2 : ((2 : ℝ) ^ (-r)) ^ 2 = (4 : ℝ) ^ (-r) := by
    rw [Real.rpow_pow_comm (by norm_num)]; norm_num
  have e3 : ((2 : ℝ) ^ (-r)) ^ (2 + 1) = (8 : ℝ) ^ (-r) := by
    rw [Real.rpow_pow_comm (by norm_num)]; norm_num
  rw [e2, e3]
  have h5 : 0 < (5 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  have h7 : 0 < (7 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  have h8 : 0 < (8 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  have h11 : 0 < (11 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  have hT1 : 1 ≤ tail (unitarySigma (-r)) 3 := by linarith
  nlinarith [mul_nonneg h8.le (sub_nonneg.2 hT1)]

/-- The merge condition for the prime `3` (with `A = 2`): `1 + 9^(-r) ≤ (1 + 27^(-r)) * T_3`. -/
theorem zubUpper_merge_three {r : ℝ} (hr1 : 1 < r) :
    1 + ((3 : ℝ) ^ (-r)) ^ 2 ≤
      (1 + ((3 : ℝ) ^ (-r)) ^ (2 + 1)) * tail (unitarySigma (-r)) 3 := by
  have hT := zubUpper_tail_three hr1
  have h := zubUpper_num_nine (r := r) (by linarith)
  have e2 : ((3 : ℝ) ^ (-r)) ^ 2 = (9 : ℝ) ^ (-r) := by
    rw [Real.rpow_pow_comm (by norm_num)]; norm_num
  rw [e2]
  have h3 : 0 < ((3 : ℝ) ^ (-r)) ^ (2 + 1) :=
    pow_pos (Real.rpow_pos_of_pos (by norm_num) _) _
  have h5 : 0 < (5 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  have h7 : 0 < (7 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  have h11 : 0 < (11 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  have hT1 : 1 ≤ tail (unitarySigma (-r)) 3 := by linarith
  nlinarith [mul_nonneg h3.le (sub_nonneg.2 hT1)]

/-- The point `1 + 3^(-r)` lies below the right end `(1 + 4^(-r)) * (1 + 9^(-r)) * T_3` of the
first flat interval. -/
theorem zubUpper_overlap {r : ℝ} (hr1 : 1 < r) (hr : r ≤ 7 / 3) :
    1 + (3 : ℝ) ^ (-r) ≤
      (1 + ((2 : ℝ) ^ (-r)) ^ 2) * (1 + ((3 : ℝ) ^ (-r)) ^ 2) * tail (unitarySigma (-r)) 3 := by
  have hT := zubUpper_tail_three hr1
  have h := zubUpper_num_three hr
  have e2 : ((2 : ℝ) ^ (-r)) ^ 2 = (4 : ℝ) ^ (-r) := by
    rw [Real.rpow_pow_comm (by norm_num)]; norm_num
  have e3 : ((3 : ℝ) ^ (-r)) ^ 2 = (9 : ℝ) ^ (-r) := by
    rw [Real.rpow_pow_comm (by norm_num)]; norm_num
  rw [e2, e3]
  have h4 : 0 < (4 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  have h9 : 0 < (9 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  have h5 : 0 < (5 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  have h7 : 0 < (7 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  have h11 : 0 < (11 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  have hT1 : 1 ≤ tail (unitarySigma (-r)) 3 := by linarith
  have hT0 : 0 ≤ tail (unitarySigma (-r)) 3 := by linarith
  nlinarith [mul_nonneg (add_nonneg h4.le h9.le) (sub_nonneg.2 hT1),
    mul_nonneg (mul_nonneg h4.le h9.le) hT0]

/-! ### The primes `7 ≤ q < 23`: a certified table at the exponent `7/3` -/

/-- The scale used in the table of primes for the exponent `7/3`. -/
def zubUpperS : ℕ := 10 ^ 10

/-- The primes `q ∈ [7, 200]` with `⌊10^10 * q^(-7/3)⌋`. -/
def zubUpperTbl : List (ℕ × ℕ) :=
  [(7, 106685297), (11, 37160687), (13, 25165110), (17, 13457132), (19, 10381057), (23, 6647143),
   (29, 3870240), (31, 3312501), (37, 2192111), (41, 1725192), (43, 1543738), (47, 1254406),
   (53, 947740), (59, 737924), (61, 682700), (67, 548477), (71, 479068), (73, 449000),
   (79, 373425), (83, 332775), (89, 282763), (97, 231312), (101, 210499), (103, 201085),
   (107, 183980), (109, 176199), (113, 161988), (127, 123345), (131, 114736), (137, 103351),
   (139, 99915), (149, 84963), (151, 82360), (157, 75202), (163, 68901), (167, 65112),
   (173, 59964), (179, 55378), (181, 53961), (191, 47598), (193, 46455), (197, 44283),
   (199, 43252)]

/-- `zubUpperTbl` lists exactly the primes in `[7, 200]`, with certified values
`⌊10^10 * q^(-7/3)⌋`. -/
theorem zubUpperTbl_tblOK : tblOK 7 3 zubUpperS 6 200 15 zubUpperTbl = true := by decide +kernel

/-- For every entry `(q, L)` of `zubUpperTbl` with `q < 23`, the later entries have
`∑ L' ≥ L + 1`. -/
theorem zubUpperTbl_sufOK : denSufOK 23 zubUpperTbl = true := by decide +kernel

/-- The condition on the large primes: for `1 < r ≤ 7/3`, every prime `q > 3` satisfies
`LargeOK`, provided the prime `5` is not mighty. -/
theorem zubUpper_largeOK {r : ℝ} (hr1 : 1 < r) (hr : r ≤ 7 / 3)
    (h5 : 1 + (5 : ℝ) ^ (-r) ≤ (1 + ((5 : ℝ) ^ (-r)) ^ 2) * tail (unitarySigma (-r)) 5)
    {q : ℕ} (hq : q.Prime) (h3 : 3 < q) : LargeOK (unitarySigma (-r)) q := by
  rcases lt_or_ge q 23 with hlt | hge
  · by_cases hq5 : q = 5
    · -- `q = 5`: the hypothesis
      subst hq5
      exact usig_largeOK_of_chain hr1 hq (by exact_mod_cast h5)
    · -- `7 ≤ q < 23`: the certified table
      have h6 : 6 < q := by
        by_contra hcon
        have : q = 4 ∨ q = 6 := by omega
        rcases this with rfl | rfl <;> norm_num at hq
      have hS : 0 < zubUpperS := by decide
      have hr' : r ≤ ((7 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) := by
        push_cast
        exact hr
      obtain ⟨F, hF, hsum⟩ := density_of_table (by norm_num : 0 < 3) hS zubUpperTbl_tblOK
        zubUpperTbl_sufOK hr' hq h6 (by omega) hlt
      exact usig_largeOK_of_sum hr1 hq F hF hsum
  · -- `q ≥ 23`
    exact usig_largeOK_of_ge hr1 (by linarith) hq hge

/-! ### The flat intervals for the primes `2` and `3` -/

/-- The four flat items for the primes `2` and `3` (with `A = 2` for both). -/
theorem zubUpper_flatR (c₂ c₃ : ℝ) :
    flatR [uOptsR c₂ 2, uOptsR c₃ 2] =
      [(1, (1 + c₂ ^ 2) * (1 + c₃ ^ 2)), (1 + c₂, (1 + c₂) * (1 + c₃ ^ 2)),
       (1 + c₃, (1 + c₂ ^ 2) * (1 + c₃)), ((1 + c₂) * (1 + c₃), (1 + c₂) * (1 + c₃))] := by
  simp [flatR, uOptsR]

/-- A union over a list of four items, regrouped (the first and the third item together). -/
theorem zubUpper_biUnion_four (g : ℝ × ℝ → Set ℝ) (a b c d : ℝ × ℝ) :
    (⋃ xy ∈ [a, b, c, d], g xy) = g a ∪ g c ∪ g b ∪ g d := by
  ext v
  simp only [Set.mem_iUnion, List.mem_cons, List.not_mem_nil, or_false, Set.mem_union,
    exists_prop]
  constructor
  · rintro ⟨xy, (rfl | rfl | rfl | rfl), h⟩ <;> tauto
  · rintro (((h | h) | h) | h)
    · exact ⟨a, by tauto, h⟩
    · exact ⟨c, by tauto, h⟩
    · exact ⟨b, by tauto, h⟩
    · exact ⟨d, by tauto, h⟩

/-! ### At most three components -/

/-- For `1 < r ≤ 7/3`, if the prime `5` is not mighty, then the closure of the range of
`σ*_{-r}` has at most three connected components. -/
theorem usig_numComponents_le_three {r : ℝ} (hr1 : 1 < r) (hr : r ≤ 7 / 3)
    (h5 : 1 + (5 : ℝ) ^ (-r) ≤ (1 + ((5 : ℝ) ^ (-r)) ^ 2) * tail (unitarySigma (-r)) 5) :
    numComponents (closure (posRange (unitarySigma (-r)))) ≤ 3 := by
  have hr0 : (0 : ℝ) < r := by linarith
  have hf := unitarySigma_isMul (-r)
  have hbd := usig_bdd hr1
  have hsmall := usig_tail_small hr1
  have hT1 : 1 ≤ tail (unitarySigma (-r)) 3 := one_le_tail hf hbd 3
  have hc2 : 0 < (2 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  have hc3 : 0 < (3 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  have hc2' : (2 : ℝ) ^ (-r) < 1 := by exact_mod_cast uc_lt_one hr0 Nat.prime_two
  have hc3' : (3 : ℝ) ^ (-r) < 1 := by exact_mod_cast uc_lt_one hr0 Nat.prime_three
  -- the options of the primes `2` and `3`: the block `{e = 0 or e ≥ 2}` and the singleton `e = 1`
  have hv2 : OptsValid (unitarySigma (-r)) 3 2 (uOptsR ((2 : ℝ) ^ (-r)) 2) :=
    uOpts_valid hc2 hc2' (usig_pow_zero r 2)
      (fun e he => by exact_mod_cast usig_prime_pow r Nat.prime_two he) hT1 (by norm_num)
      (zubUpper_merge_two hr1 hr)
  have hv3 : OptsValid (unitarySigma (-r)) 3 3 (uOptsR ((3 : ℝ) ^ (-r)) 2) :=
    uOpts_valid hc3 hc3' (usig_pow_zero r 3)
      (fun e he => by exact_mod_cast usig_prime_pow r Nat.prime_three he) hT1 (by norm_num)
      (zubUpper_merge_three hr1)
  have hopts : List.Forall₂ (OptsValid (unitarySigma (-r)) 3) [2, 3]
      [uOptsR ((2 : ℝ) ^ (-r)) 2, uOptsR ((3 : ℝ) ^ (-r)) 2] :=
    List.Forall₂.cons hv2 (List.Forall₂.cons hv3 List.Forall₂.nil)
  have hnd : ([2, 3] : List ℕ).Nodup := by decide
  have hps : ∀ p ∈ ([2, 3] : List ℕ), p.Prime ∧ p ≤ 3 := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num
  have hall : ∀ p : ℕ, p.Prime → p ≤ 3 → p ∈ ([2, 3] : List ℕ) := by
    intro p hp hle
    interval_cases p <;> first | (simp; done) | (exfalso; revert hp; norm_num)
  have hlarge : ∀ q : ℕ, q.Prime → 3 < q → LargeOK (unitarySigma (-r)) q :=
    fun q hq h3 => zubUpper_largeOK hr1 hr h5 hq h3
  -- the structure theorem: the closure is the union of four intervals
  have hcl := closure_posRange_eq hf hbd hnd hps hall hopts hlarge hsmall
  rw [zubUpper_flatR, zubUpper_biUnion_four] at hcl
  dsimp only at hcl
  -- the intervals `[1, (1 + 4^(-r)) (1 + 9^(-r)) T_3]` and
  -- `[1 + 3^(-r), (1 + 4^(-r)) (1 + 3^(-r)) T_3]` share the point `1 + 3^(-r)`
  have hsq2 : 0 < ((2 : ℝ) ^ (-r)) ^ 2 := pow_pos hc2 2
  refine numComponents_le_three hcl
    (IsPreconnected.union (1 + (3 : ℝ) ^ (-r)) ⟨?_, ?_⟩ ⟨?_, ?_⟩ isPreconnected_Icc
      isPreconnected_Icc) isPreconnected_Icc isPreconnected_Icc
  · linarith
  · exact zubUpper_overlap hr1 hr
  · exact le_refl _
  · nlinarith [mul_nonneg (mul_pos hsq2 (by linarith : (0 : ℝ) < 1 + (3 : ℝ) ^ (-r))).le
      (by linarith : (0 : ℝ) ≤ tail (unitarySigma (-r)) 3),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + (3 : ℝ) ^ (-r)) (sub_nonneg.2 hT1)]

end DivRanges
