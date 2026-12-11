/-
Lower semicontinuity of the number of connected components.

If `n ≤ numComponents (closure (F '' C))`, then the same inequality holds for every function `G`
which is uniformly close to `F` on `C` (`numComponents_closure_image_lsc`).  The functions
`σ*_{-r}` depend continuously on `r`, uniformly in the argument: for `1 < r ≤ r'` and every `m`,
`0 ≤ σ*_{-r}(m) - σ*_{-r'}(m) ≤ ζ(r) - ζ(r')`.  Hence for every set `C` of positive integers the
number of connected components of the closure of `σ*_{-r}(C)` is a lower semicontinuous function
of `r > 1` (`usig_numComponents_lsc`); in particular this holds for `N*(-r)` (`Nstar_lsc`).
-/
import UnitaryRanges.LargeLower

namespace DivRanges

open Set

/-! ### Uniform perturbations -/

theorem exists_pos_forall_le {ι : Type*} (I : Finset ι) (ρ : ι → ℝ) (hρ : ∀ i ∈ I, 0 < ρ i) :
    ∃ η : ℝ, 0 < η ∧ ∀ i ∈ I, η ≤ ρ i := by
  classical
  revert hρ
  refine Finset.induction_on I ?_ ?_
  · intro _
    exact ⟨1, one_pos, fun i hi => by simp at hi⟩
  · intro a J _ ih hρ
    obtain ⟨η, hη, h⟩ := ih (fun i hi => hρ i (Finset.mem_insert_of_mem hi))
    refine ⟨min η (ρ a), lt_min hη (hρ a (Finset.mem_insert_self a J)), fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h i hi)

/-- The number of connected components of the closure of the image is lower semicontinuous with
respect to uniform perturbations of the function. -/
theorem numComponents_closure_image_lsc {α : Type*} (F : α → ℝ) (C : Set α) {n : ℕ}
    (h : (n : ℕ∞) ≤ numComponents (closure (F '' C))) :
    ∃ η : ℝ, 0 < η ∧ ∀ G : α → ℝ, (∀ m ∈ C, |G m - F m| ≤ η) →
      (n : ℕ∞) ≤ numComponents (closure (G '' C)) := by
  classical
  obtain ⟨s, hcard, hsK, hsep⟩ := exists_sepIn_of_le h
  -- for every pair of points of `s` a separating point together with a margin
  have hpair : ∀ x ∈ s, ∀ y ∈ s, x < y →
      ∃ g μ : ℝ, 0 < μ ∧ (∀ m ∈ C, μ ≤ |F m - g|) ∧ x + μ ≤ g ∧ g + μ ≤ y := by
    intro x hx y hy hxy
    obtain ⟨g, hg, hxg, hgy⟩ := hsep x hx y hy hxy
    have hdist : ∃ ρ : ℝ, 0 < ρ ∧ ∀ m ∈ C, ρ ≤ |F m - g| := by
      by_contra hcon
      apply hg
      rw [Metric.mem_closure_iff]
      intro ε hε
      by_contra hcon2
      apply hcon
      refine ⟨ε, hε, fun m hm => ?_⟩
      by_contra hlt
      apply hcon2
      refine ⟨F m, ⟨m, hm, rfl⟩, ?_⟩
      rw [Real.dist_eq, abs_sub_comm]
      exact not_le.mp hlt
    obtain ⟨ρ, hρ, hρ'⟩ := hdist
    refine ⟨g, min ρ (min (g - x) (y - g)),
      lt_min hρ (lt_min (by linarith) (by linarith)),
      fun m hm => (min_le_left _ _).trans (hρ' m hm), ?_, ?_⟩
    · have := (min_le_right ρ (min (g - x) (y - g))).trans (min_le_left _ _)
      linarith
    · have := (min_le_right ρ (min (g - x) (y - g))).trans (min_le_right _ _)
      linarith
  choose! g μ hμ using hpair
  -- a uniform margin
  obtain ⟨η₀, hη₀, hle⟩ := exists_pos_forall_le ((s ×ˢ s).filter (fun p => p.1 < p.2))
    (fun p => μ p.1 p.2) (fun p hp => by
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp1
      exact (hμ p.1 h1 p.2 h2 hp2).1)
  have hle' : ∀ x ∈ s, ∀ y ∈ s, x < y → η₀ ≤ μ x y := fun x hx y hy hxy =>
    hle (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩)
  have hη3 : 0 < η₀ / 3 := by positivity
  refine ⟨η₀ / 3, hη3, fun G hG => ?_⟩
  -- every point of `s` is approximated by a value of `F`
  have happ : ∀ x ∈ s, ∃ m, m ∈ C ∧ |F m - x| < η₀ / 3 := by
    intro x hx
    obtain ⟨_, ⟨m, hm, rfl⟩, hd⟩ := Metric.mem_closure_iff.mp (hsK x hx) (η₀ / 3) hη3
    rw [Real.dist_eq, abs_sub_comm] at hd
    exact ⟨m, hm, hd⟩
  choose m hmC hmx using happ
  refine le_numComponents_of_separated
    (fun i => G (m (s.orderEmbOfFin hcard i) (s.orderEmbOfFin_mem hcard i)))
    (fun i => subset_closure ⟨_, hmC _ (s.orderEmbOfFin_mem hcard i), rfl⟩) (fun i j hij => ?_)
  have hx := s.orderEmbOfFin_mem hcard i
  have hy := s.orderEmbOfFin_mem hcard j
  have hxy : s.orderEmbOfFin hcard i < s.orderEmbOfFin hcard j :=
    (s.orderEmbOfFin hcard).strictMono hij
  obtain ⟨-, hfar, hxg, hgy⟩ := hμ _ hx _ hy hxy
  have hη := hle' _ hx _ hy hxy
  refine ⟨g (s.orderEmbOfFin hcard i) (s.orderEmbOfFin hcard j), ?_, ?_, ?_⟩
  · intro hmem
    obtain ⟨_, ⟨m', hm', rfl⟩, hd⟩ := Metric.mem_closure_iff.mp hmem (η₀ / 3) hη3
    rw [Real.dist_eq] at hd
    have h1 := hfar m' hm'
    have h2 := abs_le.mp (hG m' hm')
    have h3 := abs_lt.mp hd
    rcases le_abs.mp h1 with h4 | h4 <;> linarith [h2.1, h2.2, h3.1, h3.2]
  · have h2 := abs_le.mp (hG _ (hmC _ hx))
    have h3 := abs_lt.mp (hmx _ hx)
    show G (m _ hx) < _
    linarith [h2.1, h2.2, h3.1, h3.2]
  · have h2 := abs_le.mp (hG _ (hmC _ hy))
    have h3 := abs_lt.mp (hmx _ hy)
    show _ < G (m _ hy)
    linarith [h2.1, h2.2, h3.1, h3.2]

/-! ### Uniform continuity of `σ*_{-r}` in `r` -/

/-- `ζ(r) = ∑_{k ≥ 1} k^(-r)` (the term with `k = 0` vanishes). -/
noncomputable def zetaR (r : ℝ) : ℝ := ∑' k : ℕ, (k : ℝ) ^ (-r)

theorem summable_zetaR {r : ℝ} (hr : 1 < r) : Summable (fun k : ℕ => (k : ℝ) ^ (-r)) :=
  Real.summable_nat_rpow.mpr (by linarith)

theorem zetaR_continuousAt {r : ℝ} (hr : 1 < r) : ContinuousAt zetaR r := by
  have hs : 1 < (1 + r) / 2 := by linarith
  have hcont : ContinuousOn zetaR (Set.Ici ((1 + r) / 2)) := by
    refine continuousOn_tsum (u := fun k : ℕ => (k : ℝ) ^ (-((1 + r) / 2))) (fun k => ?_)
      (summable_zetaR hs) (fun k x hx => ?_)
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · refine (continuousOn_const (c := (0 : ℝ))).congr fun x hx => ?_
        have hx' : (1 + r) / 2 ≤ x := hx
        simp only [Nat.cast_zero]
        exact Real.zero_rpow (by linarith)
      · have hk' : (k : ℝ) ≠ 0 := by positivity
        have h1 : Continuous (fun y : ℝ => (k : ℝ) ^ y) :=
          continuous_iff_continuousAt.mpr fun b => Real.continuousAt_const_rpow hk'
        exact (h1.comp continuous_neg).continuousOn
    · have hx' : (1 + r) / 2 ≤ x := hx
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _)]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp only [Nat.cast_zero]
        rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
      · exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk) (by linarith)
  exact hcont.continuousAt (Ici_mem_nhds (by linarith))

/-- For `1 < r ≤ r'` and every `m`: `|σ*_{-r}(m) - σ*_{-r'}(m)| ≤ ζ(r) - ζ(r')`. -/
theorem usig_sub_le_zetaR {r r' : ℝ} (hr : 1 < r) (hrr' : r ≤ r') (m : ℕ) :
    |unitarySigma (-r) m - unitarySigma (-r') m| ≤ zetaR r - zetaR r' := by
  have hr' : 1 < r' := by linarith
  have hnn : ∀ k : ℕ, 0 ≤ (k : ℝ) ^ (-r) - (k : ℝ) ^ (-r') := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [Nat.cast_zero]
      rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
      simp
    · have := Real.rpow_le_rpow_of_exponent_le (x := (k : ℝ)) (by exact_mod_cast hk)
        (show -r' ≤ -r by linarith)
      linarith
  have hsum := (summable_zetaR hr).hasSum.sub (summable_zetaR hr').hasSum
  have h1 : unitarySigma (-r) m - unitarySigma (-r') m =
      ∑ d ∈ udiv m, ((d : ℝ) ^ (-r) - (d : ℝ) ^ (-r')) := by
    rw [unitarySigma_eq_sum_udiv, unitarySigma_eq_sum_udiv, Finset.sum_sub_distrib]
  have h2 : zetaR r - zetaR r' = ∑' k : ℕ, ((k : ℝ) ^ (-r) - (k : ℝ) ^ (-r')) :=
    hsum.tsum_eq.symm
  rw [h1, h2, abs_of_nonneg (Finset.sum_nonneg fun d _ => hnn d)]
  exact hsum.summable.sum_le_tsum _ (fun k _ => hnn k)

/-- The functions `σ*_{-r}` are close to `σ*_{-r₀}`, uniformly in the argument, when `r` is close
to `r₀`. -/
theorem usig_uniform_close {r₀ : ℝ} (hr₀ : 1 < r₀) {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, |r - r₀| < ε →
      1 < r ∧ ∀ m : ℕ, |unitarySigma (-r) m - unitarySigma (-r₀) m| ≤ η := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp (zetaR_continuousAt hr₀) η hη
  refine ⟨min δ (r₀ - 1), lt_min hδ (by linarith), fun r hr => ?_⟩
  have h1 : |r - r₀| < δ := lt_of_lt_of_le hr (min_le_left _ _)
  have h2 : |r - r₀| < r₀ - 1 := lt_of_lt_of_le hr (min_le_right _ _)
  have hr1 : 1 < r := by
    have := (abs_lt.mp h2).1
    linarith
  refine ⟨hr1, fun m => ?_⟩
  have hd : dist (zetaR r) (zetaR r₀) < η := h (by rw [Real.dist_eq]; exact h1)
  rw [Real.dist_eq] at hd
  have hd' := abs_lt.mp hd
  rcases le_total r r₀ with hle | hle
  · have := usig_sub_le_zetaR hr1 hle m
    linarith [hd'.2]
  · have := usig_sub_le_zetaR hr₀ hle m
    rw [abs_sub_comm] at this
    linarith [hd'.1]

/-! ### Lower semicontinuity in the exponent -/

/-- **Lower semicontinuity.**  Let `C` be a set of integers and `r₀ > 1`.  If the closure of
`σ*_{-r₀}(C)` has at least `n` connected components, then the same holds for the closure of
`σ*_{-r}(C)` for all `r` in a neighbourhood of `r₀`. -/
theorem usig_numComponents_lsc (C : Set ℕ) {r₀ : ℝ} (hr₀ : 1 < r₀) {n : ℕ}
    (h : (n : ℕ∞) ≤ numComponents (closure (unitarySigma (-r₀) '' C))) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, |r - r₀| < ε →
      (n : ℕ∞) ≤ numComponents (closure (unitarySigma (-r) '' C)) := by
  obtain ⟨η, hη, hG⟩ := numComponents_closure_image_lsc _ C h
  obtain ⟨ε, hε, hclose⟩ := usig_uniform_close hr₀ hη
  exact ⟨ε, hε, fun r hr => hG _ fun m _ => (hclose r hr).2 m⟩

/-- **Lower semicontinuity of `N*`.**  If `N*(-r₀) ≥ n` for some `r₀ > 1`, then `N*(-r) ≥ n` for
all `r` in a neighbourhood of `r₀`. -/
theorem Nstar_lsc {r₀ : ℝ} (hr₀ : 1 < r₀) {n : ℕ} (h : (n : ℕ∞) ≤ Nstar (-r₀)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, |r - r₀| < ε → (n : ℕ∞) ≤ Nstar (-r) :=
  usig_numComponents_lsc {n | 0 < n} hr₀ h

end DivRanges
