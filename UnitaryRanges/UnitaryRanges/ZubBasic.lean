/-
General facts about the unitary divisor function `σ*_{-r}` for an arbitrary exponent `r > 1`
(boundedness, small tails, the condition on large primes), density of primes from a certified
table at an arbitrary rational exponent, and lemmas for bounding the number of connected
components of a set of real numbers.  These are used in the proofs that `N*(t) ≠ 4` and
`N*(t) ≠ 6` for all `t`.
-/
import UnitaryRanges.Unitary

namespace DivRanges

open Set

/-! ### Boundedness and small tails for every exponent `r > 1` -/

/-- `σ*_{-r}(n) ≤ exp (∑_{p ∣ n} p^(-r))`. -/
theorem usig_le_exp_sum {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) :
    unitarySigma (-r) n ≤ Real.exp (∑ p ∈ n.primeFactors, (p : ℝ) ^ (-r)) := by
  rw [unitarySigma_eq_prod (-r) hn, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun p _ => ?_) (fun p hp => ?_)
  · have h0 : (0 : ℝ) ≤ ((p : ℝ) ^ n.factorization p) ^ (-r) :=
      Real.rpow_nonneg (pow_nonneg (Nat.cast_nonneg p) _) _
    linarith
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hk : 0 < n.factorization p :=
      hpp.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hp)
    have hc0 := uc_pos r hpp
    have hc1 := uc_lt_one hr hpp
    -- `(p^k)^(-r) = (p^(-r))^k ≤ p^(-r) ≤ exp (p^(-r)) - 1`
    have e : ((p : ℝ) ^ n.factorization p) ^ (-r) = ((p : ℝ) ^ (-r)) ^ n.factorization p := by
      rw [← Real.rpow_natCast_mul (Nat.cast_nonneg p),
        ← Real.rpow_mul_natCast (Nat.cast_nonneg p), mul_comm]
    rw [e]
    have h1 : ((p : ℝ) ^ (-r)) ^ n.factorization p ≤ (p : ℝ) ^ (-r) :=
      pow_le_of_le_one hc0.le hc1.le hk.ne'
    have h2 := Real.add_one_le_exp ((p : ℝ) ^ (-r))
    linarith

/-- `σ*_{-r}` is bounded for `r > 1`. -/
theorem usig_bdd {r : ℝ} (hr : 1 < r) :
    ∃ B : ℝ, ∀ n : ℕ, 0 < n → unitarySigma (-r) n ≤ B := by
  have hsum : Summable (fun k : ℕ => (k : ℝ) ^ (-r)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  refine ⟨Real.exp (∑' k : ℕ, (k : ℝ) ^ (-r)), fun n hn => ?_⟩
  refine (usig_le_exp_sum (by linarith) hn).trans (Real.exp_le_exp.mpr ?_)
  exact hsum.sum_le_tsum _ (fun i _ => Real.rpow_nonneg (Nat.cast_nonneg i) _)

/-- Hypothesis (C) of the structure theorem for `σ*_{-r}`, `r > 1`. -/
theorem usig_tail_small {r : ℝ} (hr : 1 < r) :
    ∀ ρ : ℝ, 1 < ρ → ∃ M : ℕ, tail (unitarySigma (-r)) M ≤ ρ := by
  intro ρ hρ
  have hr0 : 0 < r := by linarith
  have hsum : Summable (fun k : ℕ => (k : ℝ) ^ (-r)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hlog : 0 < Real.log ρ := Real.log_pos hρ
  -- the tails `∑_{k ≥ M} k^(-r)` of the convergent series tend to `0`
  have htend := tendsto_sum_nat_add (fun k : ℕ => (k : ℝ) ^ (-r))
  obtain ⟨M, hM⟩ := ((tendsto_order.1 htend).2 _ hlog).exists
  refine ⟨M, tail_le_of_forall fun n hn => ?_⟩
  -- all prime factors of an `M`-rough number are `> M`
  have hgt : ∀ p ∈ n.primeFactors, M < p := fun p hp =>
    hn.2 p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  have hsumM : Summable (fun k : ℕ => ((k + M : ℕ) : ℝ) ^ (-r)) :=
    (summable_nat_add_iff M).mpr hsum
  have hinj : Set.InjOn (fun p : ℕ => p - M) (n.primeFactors : Set ℕ) := by
    intro a ha b hb hab
    have ha' := hgt a ha
    have hb' := hgt b hb
    simp only at hab
    omega
  have h2 : ∑ p ∈ n.primeFactors, (p : ℝ) ^ (-r) ≤ ∑' k : ℕ, ((k + M : ℕ) : ℝ) ^ (-r) := by
    calc ∑ p ∈ n.primeFactors, (p : ℝ) ^ (-r)
        = ∑ p ∈ n.primeFactors, (((p - M) + M : ℕ) : ℝ) ^ (-r) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [Nat.sub_add_cancel (hgt p hp).le]
      _ = ∑ k ∈ n.primeFactors.image (fun p : ℕ => p - M), ((k + M : ℕ) : ℝ) ^ (-r) := by
          rw [Finset.sum_image hinj]
      _ ≤ ∑' k : ℕ, ((k + M : ℕ) : ℝ) ^ (-r) :=
          hsumM.sum_le_tsum _ (fun i _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  calc unitarySigma (-r) n ≤ Real.exp (∑ p ∈ n.primeFactors, (p : ℝ) ^ (-r)) :=
        usig_le_exp_sum hr0 hn.1
    _ ≤ Real.exp (Real.log ρ) := Real.exp_le_exp.mpr (h2.trans hM.le)
    _ = ρ := Real.exp_log (by linarith)

/-- A lower bound for the tail: the product of distinct primes `> k` is `k`-rough. -/
theorem usig_one_add_sum_le_tail {r : ℝ} (hr : 1 < r) {k : ℕ} (F : Finset ℕ)
    (hF : ∀ q ∈ F, q.Prime ∧ k < q) :
    1 + ∑ q ∈ F, (q : ℝ) ^ (-r) ≤ tail (unitarySigma (-r)) k := by
  have hb := usig_bdd hr
  calc 1 + ∑ q' ∈ F, (q' : ℝ) ^ (-r) ≤ ∏ q' ∈ F, (1 + (q' : ℝ) ^ (-r)) :=
        unitary_one_add_sum_le_prod F _ (fun i hi => (uc_pos r (hF i hi).1).le)
    _ = unitarySigma (-r) (∏ q' ∈ F, q') :=
        (usig_prod_primes r F fun q' hq' => (hF q' hq').1).symm
    _ ≤ tail (unitarySigma (-r)) k := le_tail hb (unitary_rough_prod_primes F hF)

/-! ### The condition on large primes -/

/-- If `1 + q^(-r) ≤ (1 + q^(-2r)) * T_q` (the prime `q` is "not mighty"), then the local factors
at `q` chain the interval `[1, T_{q-1}]`. -/
theorem usig_largeOK_of_chain {r : ℝ} (hr : 1 < r) {q : ℕ} (hq : q.Prime)
    (h : 1 + (q : ℝ) ^ (-r) ≤ (1 + ((q : ℝ) ^ (-r)) ^ 2) * tail (unitarySigma (-r)) q) :
    LargeOK (unitarySigma (-r)) q := by
  have hf := unitarySigma_isMul (-r)
  have hb := usig_bdd hr
  have hr0 : (0 : ℝ) < r := by linarith
  have hc0 := uc_pos r hq
  have hc1 := uc_lt_one hr0 hq
  have hpred : tail (unitarySigma (-r)) (q - 1) ≤
      (1 + (q : ℝ) ^ (-r)) * tail (unitarySigma (-r)) q :=
    tail_pred_le hf hb hq (usig_prime_pow_le hr0 hq)
  have hT1 : 1 ≤ tail (unitarySigma (-r)) q := one_le_tail hf hb q
  have hmerge : 1 + ((q : ℝ) ^ (-r)) ^ 1 ≤
      (1 + ((q : ℝ) ^ (-r)) ^ (1 + 1)) * tail (unitarySigma (-r)) q := by
    rw [pow_one]; exact h
  intro v hv1 hv ρ hρ
  by_cases hvt : v ≤ tail (unitarySigma (-r)) q
  · refine ⟨0, ?_, ?_⟩
    · rw [usig_pow_zero]; exact hv1
    · rw [usig_pow_zero, one_mul]
      nlinarith
  · have hvt' := not_le.1 hvt
    have hv' : v ≤ (1 + ((q : ℝ) ^ (-r)) ^ 1) * tail (unitarySigma (-r)) q := by
      rw [pow_one]; exact hv.trans hpred
    obtain ⟨e, he, h1, h2⟩ := ublock_fill hc0 hc1 hmerge hT1 le_rfl hvt' hv'
    have he0 : 0 < e := by omega
    refine ⟨e, ?_, ?_⟩
    · rw [usig_prime_pow r hq he0]; exact h1
    · rw [usig_prime_pow r hq he0]
      have h0 : 0 ≤ (1 + ((q : ℝ) ^ (-r)) ^ e) * tail (unitarySigma (-r)) q := by positivity
      nlinarith

/-- The condition on the large prime `q` follows from `q^(-r) ≤ ∑_{q' ∈ F} q'^(-r)` for a finite
set `F` of larger primes. -/
theorem usig_largeOK_of_sum {r : ℝ} (hr : 1 < r) {q : ℕ} (hq : q.Prime) (F : Finset ℕ)
    (hF : ∀ q' ∈ F, q'.Prime ∧ q < q') (h : (q : ℝ) ^ (-r) ≤ ∑ q' ∈ F, (q' : ℝ) ^ (-r)) :
    LargeOK (unitarySigma (-r)) q := by
  have h1 := usig_one_add_sum_le_tail hr F hF
  have hT : 1 + (q : ℝ) ^ (-r) ≤ tail (unitarySigma (-r)) q := by linarith
  refine usig_largeOK_of_chain hr hq ?_
  have h2 : 0 ≤ ((q : ℝ) ^ (-r)) ^ 2 := by positivity
  have h3 : 0 ≤ ((q : ℝ) ^ (-r)) ^ 2 * tail (unitarySigma (-r)) q :=
    mul_nonneg h2 (by linarith [uc_pos r hq])
  linarith

/-- The condition on large primes holds for all primes `q ≥ 23` when `1 < r ≤ 108/25`. -/
theorem usig_largeOK_of_ge {r : ℝ} (hr1 : 1 < r) (hr : r ≤ 108 / 25) {q : ℕ} (hq : q.Prime)
    (h23 : 23 ≤ q) : LargeOK (unitarySigma (-r)) q := by
  obtain ⟨F, hF, hsum⟩ := density (by linarith) hr hq h23
  exact usig_largeOK_of_sum hr1 hq F hF hsum

/-! ### Density from a certified table, for an arbitrary rational exponent -/

/-- If `tbl` lists the primes in `(P, X]` with certified values `L = ⌊S * q^(-a/b)⌋` and, for every
entry with `q < B`, the later entries satisfy `∑ L' ≥ L + 1`, then for every real `r ≤ a/b` and
every prime `P < q ≤ X` with `q < B` there is a finite set `F` of larger primes with
`q^(-r) ≤ ∑_{q' ∈ F} q'^(-r)`. -/
theorem density_of_table {a b S P X bd B : ℕ} {tbl : List (ℕ × ℕ)} (hb : 0 < b) (hS : 0 < S)
    (htbl : tblOK a b S P X bd tbl = true) (hsuf : denSufOK B tbl = true)
    {r : ℝ} (hr : r ≤ (a : ℝ) / b) {q : ℕ} (hq : q.Prime) (hPq : P < q) (hqX : q ≤ X)
    (hqB : q < B) :
    ∃ F : Finset ℕ, (∀ q' ∈ F, q'.Prime ∧ q < q') ∧
      (q : ℝ) ^ (-r) ≤ ∑ q' ∈ F, (q' : ℝ) ^ (-r) := by
  obtain ⟨hnd, hmem, hval⟩ := tblOK_sound hb htbl
  have hqmem : q ∈ tbl.map Prod.fst := (hmem q).mpr ⟨hq, hPq, hqX⟩
  obtain ⟨⟨q0, L⟩, hx, hq0⟩ := List.mem_map.mp hqmem
  have hq0' : q0 = q := hq0
  subst hq0'
  have hsuf' := denSufOK_sound hsuf hx hqB
  have hfil : ∀ y ∈ tbl.filter fun y => decide (q0 < y.1), y ∈ tbl ∧ q0 < y.1 := by
    intro y hy
    have hy' := List.mem_filter.mp hy
    exact ⟨hy'.1, by simpa using hy'.2⟩
  have hSpos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hqpos : (0 : ℝ) < q0 := by exact_mod_cast hq.pos
  -- `F` consists of the later primes of the table
  have hF : ∀ q' ∈ ((tbl.filter fun y => decide (q0 < y.1)).map Prod.fst).toFinset,
      q'.Prime ∧ q0 < q' := by
    intro q' hq'
    rw [List.mem_toFinset, List.mem_map] at hq'
    obtain ⟨y, hy, rfl⟩ := hq'
    obtain ⟨hy1, hy2⟩ := hfil y hy
    exact ⟨((hmem y.1).mp (List.mem_map_of_mem hy1)).1, hy2⟩
  -- the inequality at the exponent `a / b`
  have hsum : (q0 : ℝ) ^ (-((a : ℝ) / b)) ≤
      ∑ q' ∈ ((tbl.filter fun y => decide (q0 < y.1)).map Prod.fst).toFinset,
        (q' : ℝ) ^ (-((a : ℝ) / b)) := by
    have hnd' : ((tbl.filter fun y => decide (q0 < y.1)).map Prod.fst).Nodup :=
      hnd.sublist (List.filter_sublist.map _)
    rw [List.sum_toFinset _ hnd']
    -- `S * q^(-s) ≤ L + 1 ≤ ∑ L' ≤ S * ∑ q'^(-s)`
    have h1 : (S : ℝ) * (q0 : ℝ) ^ (-((a : ℝ) / b)) ≤ (L : ℝ) + 1 := (hval (q0, L) hx).2
    have h2 : (L : ℝ) + 1 ≤
        (((tbl.filter fun y => decide (q0 < y.1)).map Prod.snd).sum : ℕ) := by
      exact_mod_cast hsuf'
    have h3 := density_list_sum_le (S := (S : ℝ))
      (fun m : ℕ => (m : ℝ) ^ (-((a : ℝ) / b)))
      (tbl.filter fun y => decide (q0 < y.1)) (fun x hx' => (hval x (hfil x hx').1).1)
    exact le_of_mul_le_mul_left (h1.trans (h2.trans h3)) hSpos
  refine ⟨_, hF, ?_⟩
  -- transfer to the exponent `r ≤ a / b`: `(q/q')^(a/b) ≤ (q/q')^r` because `0 < q/q' ≤ 1`
  have h0 : (1 : ℝ) ≤ ∑ q' ∈ ((tbl.filter fun y => decide (q0 < y.1)).map Prod.fst).toFinset,
      ((q0 : ℝ) / q') ^ ((a : ℝ) / b) := by
    rw [density_sum_div_rpow]
    calc (1 : ℝ) = (q0 : ℝ) ^ ((a : ℝ) / b) * (q0 : ℝ) ^ (-((a : ℝ) / b)) := by
          rw [← Real.rpow_add hqpos, add_neg_cancel, Real.rpow_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hqpos.le _)
  have h1 : (1 : ℝ) ≤ ∑ q' ∈ ((tbl.filter fun y => decide (q0 < y.1)).map Prod.fst).toFinset,
      ((q0 : ℝ) / q') ^ r := by
    refine h0.trans (Finset.sum_le_sum fun q' hq' => ?_)
    have hlt : q0 < q' := (hF q' hq').2
    have hq'pos : (0 : ℝ) < q' := by
      have : 0 < q' := by omega
      exact_mod_cast this
    have hle : (q0 : ℝ) ≤ q' := by exact_mod_cast hlt.le
    exact Real.rpow_le_rpow_of_exponent_ge (div_pos hqpos hq'pos) ((div_le_one hq'pos).mpr hle) hr
  rw [density_sum_div_rpow] at h1
  have hqr : 0 < (q0 : ℝ) ^ r := Real.rpow_pos_of_pos hqpos r
  rw [Real.rpow_neg hqpos.le, inv_le_iff_one_le_mul₀' hqr]
  exact h1

/-! ### Bounds for the number of connected components -/

/-- Two points of `K` lying in a common preconnected subset of `K` are in the same connected
component of `K`. -/
theorem connectedComponents_mk_eq_of_isPreconnected {K V : Set ℝ} (hVK : V ⊆ K)
    (hV : IsPreconnected V) {x y : ℝ} (hx : x ∈ V) (hy : y ∈ V) :
    (ConnectedComponents.mk (⟨x, hVK hx⟩ : ↥K)) = ConnectedComponents.mk (⟨y, hVK hy⟩ : ↥K) := by
  have hpre : IsPreconnected ((Subtype.val : ↥K → ℝ) ⁻¹' V) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    have himg : (Subtype.val : ↥K → ℝ) '' (Subtype.val ⁻¹' V) = V := by
      rw [Subtype.image_preimage_coe]
      exact inter_eq_right.2 hVK
    rw [himg]
    exact hV
  have hsub := hpre.subset_connectedComponent (x := (⟨y, hVK hy⟩ : ↥K)) hy
  exact ConnectedComponents.coe_eq_coe'.mpr (hsub hx)

/-- A set covered by `n` preconnected subsets has at most `n` connected components. -/
theorem numComponents_le_of_cover {K : Set ℝ} {n : ℕ} (V : Fin n → Set ℝ)
    (hsub : ∀ i, V i ⊆ K) (hcov : ∀ x ∈ K, ∃ i, x ∈ V i) (hV : ∀ i, IsPreconnected (V i)) :
    numComponents K ≤ n := by
  unfold numComponents
  -- every component contains a point of some `V i`; this choice of `i` is injective
  have hex : ∀ c : ConnectedComponents ↥K, ∃ i : Fin n, ∃ x : ℝ, ∃ hx : x ∈ V i,
      ConnectedComponents.mk (⟨x, hsub i hx⟩ : ↥K) = c := by
    intro c
    obtain ⟨⟨x, hxK⟩, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨i, hi⟩ := hcov x hxK
    exact ⟨i, x, hi, rfl⟩
  choose f g hg1 hg2 using hex
  have hinj : Function.Injective f := by
    intro c c' hcc
    have h1 : g c ∈ V (f c') := hcc ▸ hg1 c
    rw [← hg2 c, ← hg2 c']
    exact connectedComponents_mk_eq_of_isPreconnected (hsub (f c')) (hV (f c')) h1 (hg1 c')
  calc ENat.card (ConnectedComponents ↥K) ≤ ENat.card (Fin n) :=
        ENat.card_le_card_of_injective hinj
    _ = n := by simp

/-- A union of three preconnected sets has at most three connected components. -/
theorem numComponents_le_three {K V₁ V₂ V₃ : Set ℝ} (hK : K = V₁ ∪ V₂ ∪ V₃)
    (h₁ : IsPreconnected V₁) (h₂ : IsPreconnected V₂) (h₃ : IsPreconnected V₃) :
    numComponents K ≤ 3 := by
  subst hK
  have h := numComponents_le_of_cover (K := V₁ ∪ V₂ ∪ V₃) (n := 3) ![V₁, V₂, V₃] ?_ ?_ ?_
  · exact_mod_cast h
  · intro i
    fin_cases i
    · exact fun x hx => Or.inl (Or.inl hx)
    · exact fun x hx => Or.inl (Or.inr hx)
    · exact fun x hx => Or.inr hx
  · rintro x ((hx | hx) | hx)
    · exact ⟨0, hx⟩
    · exact ⟨1, hx⟩
    · exact ⟨2, hx⟩
  · intro i
    fin_cases i
    · exact h₁
    · exact h₂
    · exact h₃

/-- If `x 0 < x 1 < ⋯` are points of `K` and any two of them are separated by a point outside
`K`, then `K` has at least `n` connected components. -/
theorem le_numComponents_of_separated {K : Set ℝ} {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, x i ∈ K)
    (hsep : ∀ i j : Fin n, i < j → ∃ g : ℝ, g ∉ K ∧ x i < g ∧ g < x j) :
    (n : ℕ∞) ≤ numComponents K := by
  unfold numComponents
  -- two separated points lie in different components: otherwise the (preconnected) image of
  -- their common component in `ℝ` would contain the interval between them
  have key : ∀ i j : Fin n, i < j →
      ConnectedComponents.mk (⟨x i, hx i⟩ : ↥K) ≠ ConnectedComponents.mk (⟨x j, hx j⟩ : ↥K) := by
    intro i j hij heq
    obtain ⟨g, hgK, hg1, hg2⟩ := hsep i j hij
    have hmem : (⟨x i, hx i⟩ : ↥K) ∈ connectedComponent (⟨x j, hx j⟩ : ↥K) :=
      ConnectedComponents.coe_eq_coe'.mp heq
    have hpre : IsPreconnected
        ((Subtype.val : ↥K → ℝ) '' connectedComponent (⟨x j, hx j⟩ : ↥K)) :=
      isPreconnected_connectedComponent.image _ continuous_subtypeVal.continuousOn
    have hi : x i ∈ (Subtype.val : ↥K → ℝ) '' connectedComponent (⟨x j, hx j⟩ : ↥K) :=
      ⟨_, hmem, rfl⟩
    have hj : x j ∈ (Subtype.val : ↥K → ℝ) '' connectedComponent (⟨x j, hx j⟩ : ↥K) :=
      ⟨_, mem_connectedComponent, rfl⟩
    have hg : g ∈ (Subtype.val : ↥K → ℝ) '' connectedComponent (⟨x j, hx j⟩ : ↥K) :=
      hpre.Icc_subset hi hj ⟨hg1.le, hg2.le⟩
    obtain ⟨⟨y, hy⟩, -, rfl⟩ := hg
    exact hgK hy
  have hinj : Function.Injective
      (fun i : Fin n => ConnectedComponents.mk (⟨x i, hx i⟩ : ↥K)) := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact key i j h hij
    · exact key j i h hij.symm
  calc (n : ℕ∞) = ENat.card (Fin n) := by simp
    _ ≤ ENat.card (ConnectedComponents ↥K) := ENat.card_le_card_of_injective hinj

/-- Five points of `K` separated by four points outside `K`: at least five components. -/
theorem five_le_numComponents {K : Set ℝ} {x₀ x₁ x₂ x₃ x₄ g₁ g₂ g₃ g₄ : ℝ}
    (hx₀ : x₀ ∈ K) (hx₁ : x₁ ∈ K) (hx₂ : x₂ ∈ K) (hx₃ : x₃ ∈ K) (hx₄ : x₄ ∈ K)
    (hg₁ : g₁ ∉ K) (hg₂ : g₂ ∉ K) (hg₃ : g₃ ∉ K) (hg₄ : g₄ ∉ K)
    (h₁ : x₀ < g₁) (h₂ : g₁ < x₁) (h₃ : x₁ < g₂) (h₄ : g₂ < x₂) (h₅ : x₂ < g₃) (h₆ : g₃ < x₃)
    (h₇ : x₃ < g₄) (h₈ : g₄ < x₄) : 5 ≤ numComponents K := by
  have h := le_numComponents_of_separated (K := K) (n := 5) ![x₀, x₁, x₂, x₃, x₄] ?_ ?_
  · exact_mod_cast h
  · intro i
    fin_cases i
    · exact hx₀
    · exact hx₁
    · exact hx₂
    · exact hx₃
    · exact hx₄
  · -- the point `x i` is separated from all later points by `g (i + 1)`
    intro i j hij
    fin_cases i
    · refine ⟨g₁, hg₁, h₁, ?_⟩
      fin_cases j
      · exact absurd hij (by decide)
      · exact h₂
      · exact show g₁ < x₂ by linarith
      · exact show g₁ < x₃ by linarith
      · exact show g₁ < x₄ by linarith
    · refine ⟨g₂, hg₂, h₃, ?_⟩
      fin_cases j
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact h₄
      · exact show g₂ < x₃ by linarith
      · exact show g₂ < x₄ by linarith
    · refine ⟨g₃, hg₃, h₅, ?_⟩
      fin_cases j
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact h₆
      · exact show g₃ < x₄ by linarith
    · refine ⟨g₄, hg₄, h₇, ?_⟩
      fin_cases j
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact absurd hij (by decide)
      · exact h₈
    · exfalso
      fin_cases j <;> exact absurd hij (by decide)

/-- A point strictly inside an interval `(a, b)` that contains no value of `f` is not in the
closure of the range of `f`. -/
theorem not_mem_closure_posRange_of_gap {f : ℕ → ℝ} {a b g : ℝ} (hag : a < g) (hgb : g < b)
    (h : ∀ n : ℕ, 0 < n → f n ≤ a ∨ b ≤ f n) : g ∉ closure (posRange f) := by
  intro hg
  rw [mem_closure_iff] at hg
  -- the open interval `(a, b)` is a neighbourhood of `g` which misses the range
  obtain ⟨y, hy, hyf⟩ := hg (Set.Ioo a b) isOpen_Ioo ⟨hag, hgb⟩
  obtain ⟨n, hn, rfl⟩ := hyf
  rcases h n hn with h1 | h1
  · exact absurd hy.1 (not_lt.2 h1)
  · exact absurd hy.2 (not_lt.2 h1)

/-- Values of `f` at positive integers lie in the closure of the range. -/
theorem mem_closure_posRange {f : ℕ → ℝ} {n : ℕ} (hn : 0 < n) : f n ∈ closure (posRange f) :=
  subset_closure ⟨n, hn, rfl⟩

end DivRanges
