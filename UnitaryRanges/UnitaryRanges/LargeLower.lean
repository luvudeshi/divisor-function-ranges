/-
Large exponents: the classification of the positive integers according to their unitary divisors
`≤ Q`, and the resulting decomposition and lower bound for the number of connected components.

Let `r ≥ Q + 1`.  If `n` and `n'` do not have the same unitary divisors `≤ Q`, let `q ≤ Q` be the
smallest integer which is a unitary divisor of exactly one of them, say of `n'`.  Then
`σ*_{-r}(n') - σ*_{-r}(n) ≥ q^(-r) - ∑_{m > q} m^(-r) > 0`.  (For the ordinary divisor function
this argument is due to Achenjang and Berger.)  Hence the classes of this classification have
closures which are separated from each other, the number of components of the closure of the
range is the sum of the corresponding numbers for the classes (`usig_numComponents_eq_sum`), and
it is at least the number of nonempty classes.  The divisors of `lcm(1, …, Q)` lie in pairwise
different classes, which gives `N*(-r) ≥ d(lcm(1, …, Q)) = ∏_{p ≤ Q} (1 + ⌊log_p Q⌋) ≥ 2^π(Q)`.
-/
import UnitaryRanges.LargeTopology
import UnitaryRanges.Main

namespace DivRanges

open Set

/-! ### A bound for `∑_{m > q} m^(-r)` -/

theorem large_step {r : ℝ} (hr : 1 < r) {x : ℝ} (hx : 1 ≤ x) :
    (x + 1) ^ (-r) * (r - 1) ≤ x ^ (1 - r) - (x + 1) ^ (1 - r) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x + 1 := by linarith
  -- `log (x + 1) - log x ≥ 1 / (x + 1)`
  have hlog : 1 / (x + 1) ≤ Real.log (x + 1) - Real.log x := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hx0 hx1)
    rw [Real.log_div hx0.ne' hx1.ne'] at h1
    have h2 : x / (x + 1) - 1 = -(1 / (x + 1)) := by field_simp; ring
    linarith
  have hexp : 1 + (r - 1) / (x + 1) ≤
      Real.exp ((r - 1) * (Real.log (x + 1) - Real.log x)) := by
    have h1 : (r - 1) / (x + 1) ≤ (r - 1) * (Real.log (x + 1) - Real.log x) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hlog (by linarith)
    have h2 := Real.add_one_le_exp ((r - 1) / (x + 1))
    have h3 := Real.exp_le_exp.mpr h1
    linarith
  have e1 : x ^ (1 - r) =
      (x + 1) ^ (1 - r) * Real.exp ((r - 1) * (Real.log (x + 1) - Real.log x)) := by
    rw [Real.rpow_def_of_pos hx0, Real.rpow_def_of_pos hx1, ← Real.exp_add]
    congr 1
    ring
  have e2 : (x + 1) ^ (-r) = (x + 1) ^ (1 - r) / (x + 1) := by
    rw [show -r = (1 - r) - 1 by ring, Real.rpow_sub_one hx1.ne']
  have hpos : 0 < (x + 1) ^ (1 - r) := Real.rpow_pos_of_pos hx1 _
  have h3 : (x + 1) ^ (1 - r) / (x + 1) * (r - 1) =
      (x + 1) ^ (1 - r) * ((r - 1) / (x + 1)) := by
    field_simp
  have h4 := mul_le_mul_of_nonneg_left hexp hpos.le
  rw [mul_add, mul_one] at h4
  rw [e1, e2, h3]
  linarith

/-- An upper bound for `∑_{m > q} m^(-r)`. -/
noncomputable def tailB (q : ℕ) (r : ℝ) : ℝ :=
  ((q : ℝ) + 1) ^ (-r) + ((q : ℝ) + 1) ^ (1 - r) / (r - 1)

theorem sum_Ioc_rpow_le {r : ℝ} (hr : 1 < r) (q N : ℕ) :
    ∑ m ∈ Finset.Ioc q (q + 1 + N), (m : ℝ) ^ (-r) ≤
      ((q : ℝ) + 1) ^ (-r) +
        (((q : ℝ) + 1) ^ (1 - r) - ((q : ℝ) + 1 + N) ^ (1 - r)) / (r - 1) := by
  have hr1 : 0 < r - 1 := by linarith
  induction N with
  | zero =>
    rw [Nat.add_zero, Nat.Ioc_succ_singleton, Finset.sum_singleton]
    simp
  | succ N ih =>
    rw [← Nat.add_assoc, Finset.sum_Ioc_succ_top (by omega)]
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hstep := large_step hr (x := (q : ℝ) + 1 + N) (by linarith)
    have e1 : ((q + 1 + N + 1 : ℕ) : ℝ) = (q : ℝ) + 1 + N + 1 := by push_cast; ring
    have e2 : (q : ℝ) + 1 + ((N + 1 : ℕ) : ℝ) = (q : ℝ) + 1 + N + 1 := by push_cast; ring
    rw [e1, e2]
    have h2 : ((q : ℝ) + 1 + N + 1) ^ (-r) ≤
        (((q : ℝ) + 1 + N) ^ (1 - r) - ((q : ℝ) + 1 + N + 1) ^ (1 - r)) / (r - 1) := by
      rw [le_div_iff₀ hr1]
      exact hstep
    have h3 : (((q : ℝ) + 1) ^ (1 - r) - ((q : ℝ) + 1 + N) ^ (1 - r)) / (r - 1) +
        (((q : ℝ) + 1 + N) ^ (1 - r) - ((q : ℝ) + 1 + N + 1) ^ (1 - r)) / (r - 1) =
        (((q : ℝ) + 1) ^ (1 - r) - ((q : ℝ) + 1 + N + 1) ^ (1 - r)) / (r - 1) := by
      rw [← add_div]
      congr 1
      ring
    linarith

/-- `∑_{m ∈ F} m^(-r) ≤ tailB q r` for every finite set `F` of integers `> q`. -/
theorem sum_rpow_le_tailB {r : ℝ} (hr : 1 < r) {q : ℕ} (F : Finset ℕ) (hF : ∀ m ∈ F, q < m) :
    ∑ m ∈ F, (m : ℝ) ^ (-r) ≤ tailB q r := by
  have hsub : F ⊆ Finset.Ioc q (q + 1 + F.sup id) := by
    intro m hm
    have h1 := hF m hm
    have h2 : m ≤ F.sup id := Finset.le_sup (f := id) hm
    exact Finset.mem_Ioc.mpr ⟨h1, by omega⟩
  have hr1 : 0 < r - 1 := by linarith
  have hnn : 0 ≤ ((q : ℝ) + 1 + (F.sup id : ℕ)) ^ (1 - r) :=
    Real.rpow_nonneg (by positivity) _
  calc ∑ m ∈ F, (m : ℝ) ^ (-r)
      ≤ ∑ m ∈ Finset.Ioc q (q + 1 + F.sup id), (m : ℝ) ^ (-r) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun m _ _ => Real.rpow_nonneg (Nat.cast_nonneg m) _)
    _ ≤ ((q : ℝ) + 1) ^ (-r) +
        (((q : ℝ) + 1) ^ (1 - r) - ((q : ℝ) + 1 + (F.sup id : ℕ)) ^ (1 - r)) / (r - 1) :=
        sum_Ioc_rpow_le hr q _
    _ ≤ tailB q r := by
        unfold tailB
        have : (((q : ℝ) + 1) ^ (1 - r) - ((q : ℝ) + 1 + (F.sup id : ℕ)) ^ (1 - r)) / (r - 1) ≤
            ((q : ℝ) + 1) ^ (1 - r) / (r - 1) :=
          div_le_div_of_nonneg_right (by linarith) hr1.le
        linarith

/-- For `1 ≤ q ≤ r - 1` the bound `tailB q r` is smaller than `q^(-r)`
(Achenjang and Berger, Lemma 5.1). -/
theorem tailB_lt {q : ℕ} (hq : 1 ≤ q) {r : ℝ} (hqr : (q : ℝ) + 1 ≤ r) :
    tailB q r < (q : ℝ) ^ (-r) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (0 : ℝ) < (q : ℝ) + 1 := by linarith
  have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hr1 : 1 < r := by linarith
  have hr0 : 0 < r - 1 := by linarith
  have e1 : tailB q r = ((q : ℝ) + 1) ^ (-r) * (1 + ((q : ℝ) + 1) / (r - 1)) := by
    unfold tailB
    have h : ((q : ℝ) + 1) ^ (1 - r) = ((q : ℝ) + 1) ^ (-r) * ((q : ℝ) + 1) := by
      rw [show 1 - r = -r + 1 by ring, Real.rpow_add_one hq1.ne']
    rw [h]
    ring
  have e2 : (q : ℝ) ^ (-r) = ((q : ℝ) + 1) ^ (-r) * (1 + 1 / (q : ℝ)) ^ r := by
    have h1 : (1 + 1 / (q : ℝ)) = ((q : ℝ) + 1) / q := by field_simp
    have hA : (0 : ℝ) < ((q : ℝ) + 1) ^ r := Real.rpow_pos_of_pos hq1 r
    have hB : (0 : ℝ) < (q : ℝ) ^ r := Real.rpow_pos_of_pos hq0 r
    rw [h1, Real.div_rpow hq1.le hq0.le, Real.rpow_neg hq1.le, Real.rpow_neg hq0.le]
    field_simp
  rw [e1, e2]
  apply mul_lt_mul_of_pos_left _ (Real.rpow_pos_of_pos hq1 _)
  have hs : (0 : ℝ) < 1 / (q : ℝ) := by positivity
  have hb := one_add_mul_self_lt_rpow_one_add (s := 1 / (q : ℝ)) (by linarith) hs.ne' hr1
  have h3 : ((q : ℝ) + 1) / (r - 1) ≤ r * (1 / (q : ℝ)) := by
    rw [div_le_iff₀ hr0]
    have h4 : r * (1 / (q : ℝ)) * (r - 1) = r * (r - 1) / q := by ring
    rw [h4, le_div_iff₀ hq0]
    exact mul_le_mul hqr (by linarith) hq0.le (by linarith)
  linarith

/-- A uniform positive constant below `q^(-r) - tailB q r` for `1 ≤ q ≤ Q`. -/
theorem exists_sep_const (Q : ℕ) {r : ℝ} (hQr : (Q : ℝ) + 1 ≤ r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q : ℕ, 1 ≤ q → q ≤ Q → tailB q r + δ ≤ (q : ℝ) ^ (-r) := by
  induction Q with
  | zero => exact ⟨1, one_pos, fun q h1 h2 => by omega⟩
  | succ Q ih =>
    have hQr' : ((Q + 1 : ℕ) : ℝ) = (Q : ℝ) + 1 := by push_cast; ring
    obtain ⟨δ, hδ, h⟩ := ih (by rw [hQr'] at hQr; linarith)
    have hlt := tailB_lt (q := Q + 1) (by omega) hQr
    refine ⟨min δ (((Q + 1 : ℕ) : ℝ) ^ (-r) - tailB (Q + 1) r), lt_min hδ (by linarith),
      fun q h1 h2 => ?_⟩
    rcases Nat.lt_or_ge q (Q + 1) with hlt' | hge
    · have h3 := h q h1 (by omega)
      have h4 := min_le_left δ (((Q + 1 : ℕ) : ℝ) ^ (-r) - tailB (Q + 1) r)
      linarith
    · have hq : q = Q + 1 := by omega
      subst hq
      have h4 := min_le_right δ (((Q + 1 : ℕ) : ℝ) ^ (-r) - tailB (Q + 1) r)
      linarith

/-! ### Unitary divisors -/

/-- The unitary divisors of `n`. -/
def udiv (n : ℕ) : Finset ℕ := n.divisors.filter (fun d => Nat.Coprime d (n / d))

/-- The unitary divisors of `n` that are at most `Q`. -/
def udivLe (Q n : ℕ) : Finset ℕ := (udiv n).filter (fun d => d ≤ Q)

theorem unitarySigma_eq_sum_udiv (t : ℝ) (n : ℕ) :
    unitarySigma t n = ∑ d ∈ udiv n, (d : ℝ) ^ t := rfl

theorem mem_udiv {n d : ℕ} : d ∈ udiv n ↔ (d ∣ n ∧ n ≠ 0) ∧ Nat.Coprime d (n / d) := by
  simp [udiv, Nat.mem_divisors]

theorem pos_of_mem_udiv {n d : ℕ} (h : d ∈ udiv n) : 0 < d :=
  Nat.pos_of_mem_divisors (Finset.mem_filter.mp h).1

theorem mem_udivLe {Q n d : ℕ} : d ∈ udivLe Q n ↔ d ∈ udiv n ∧ d ≤ Q := Finset.mem_filter

theorem udivLe_mem_powerset (Q n : ℕ) : udivLe Q n ∈ (Finset.range (Q + 1)).powerset := by
  rw [Finset.mem_powerset]
  intro d hd
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_udivLe.mp hd).2)

theorem one_mem_udiv {n : ℕ} (hn : 0 < n) : 1 ∈ udiv n := by
  rw [mem_udiv]
  exact ⟨⟨one_dvd n, hn.ne'⟩, Nat.coprime_one_left _⟩

/-! ### Separation of the classes -/

/-- If `q` is a unitary divisor of `n'` but not of `n`, and every unitary divisor of `n` which is
not a unitary divisor of `n'` is larger than `q`, then
`σ*_{-r}(n') - σ*_{-r}(n) ≥ q^(-r) - tailB q r`. -/
theorem usig_sep_aux {r : ℝ} (hr : 1 < r) {n n' q : ℕ} (hq : q ∈ udiv n') (hqn : q ∉ udiv n)
    (hmin : ∀ e ∈ udiv n, e ∉ udiv n' → q < e) :
    unitarySigma (-r) n + ((q : ℝ) ^ (-r) - tailB q r) ≤ unitarySigma (-r) n' := by
  classical
  have h1 : ∑ d ∈ (udiv n).filter (fun d => d ∈ udiv n'), (d : ℝ) ^ (-r) +
      ∑ d ∈ (udiv n).filter (fun d => ¬ d ∈ udiv n'), (d : ℝ) ^ (-r) = unitarySigma (-r) n :=
    Finset.sum_filter_add_sum_filter_not (udiv n) (fun d => d ∈ udiv n') _
  have h2 : ∑ d ∈ (udiv n').filter (fun d => d ∈ udiv n), (d : ℝ) ^ (-r) +
      ∑ d ∈ (udiv n').filter (fun d => ¬ d ∈ udiv n), (d : ℝ) ^ (-r) = unitarySigma (-r) n' :=
    Finset.sum_filter_add_sum_filter_not (udiv n') (fun d => d ∈ udiv n) _
  have h3 : ∑ d ∈ (udiv n).filter (fun d => ¬ d ∈ udiv n'), (d : ℝ) ^ (-r) ≤ tailB q r :=
    sum_rpow_le_tailB hr _ fun m hm =>
      hmin m (Finset.mem_filter.mp hm).1 (Finset.mem_filter.mp hm).2
  have h4 : (q : ℝ) ^ (-r) ≤ ∑ d ∈ (udiv n').filter (fun d => ¬ d ∈ udiv n), (d : ℝ) ^ (-r) :=
    Finset.single_le_sum (f := fun d : ℕ => (d : ℝ) ^ (-r))
      (fun d _ => Real.rpow_nonneg (Nat.cast_nonneg d) _) (Finset.mem_filter.mpr ⟨hq, hqn⟩)
  have h5 : (udiv n).filter (fun d => d ∈ udiv n') = (udiv n').filter (fun d => d ∈ udiv n) := by
    ext d
    simp only [Finset.mem_filter]
    tauto
  rw [h5] at h1
  linarith

/-- Two different classes are separated, in an order which depends only on the classes. -/
theorem usig_class_sep {Q : ℕ} {r : ℝ} (hr : 1 < r) {δ : ℝ}
    (hδ : ∀ q : ℕ, 1 ≤ q → q ≤ Q → tailB q r + δ ≤ (q : ℝ) ^ (-r))
    {a b : Finset ℕ} (hab : a ≠ b) :
    (∀ n n' : ℕ, udivLe Q n = a → udivLe Q n' = b →
        unitarySigma (-r) n + δ ≤ unitarySigma (-r) n') ∨
    (∀ n n' : ℕ, udivLe Q n = a → udivLe Q n' = b →
        unitarySigma (-r) n' + δ ≤ unitarySigma (-r) n) := by
  classical
  -- the smallest element of the symmetric difference
  have hne : ((a \ b) ∪ (b \ a)).Nonempty := by
    refine Finset.nonempty_of_ne_empty fun h => ?_
    rw [Finset.union_eq_empty, Finset.sdiff_eq_empty_iff_subset,
      Finset.sdiff_eq_empty_iff_subset] at h
    exact hab (Finset.Subset.antisymm h.1 h.2)
  have hqmem := Finset.min'_mem _ hne
  have hqmin : ∀ e ∈ (a \ b) ∪ (b \ a), ((a \ b) ∪ (b \ a)).min' hne ≤ e :=
    fun e he => Finset.min'_le _ e he
  have key : ∀ (a b : Finset ℕ) (q : ℕ), q ∈ b → q ∉ a →
      (∀ e, e ∈ a → e ∉ b → q ≤ e) →
      ∀ n n' : ℕ, udivLe Q n = a → udivLe Q n' = b →
        unitarySigma (-r) n + δ ≤ unitarySigma (-r) n' := by
    intro a b q hqb hqa hmin n n' hna hnb
    have hq' : q ∈ udivLe Q n' := by rw [hnb]; exact hqb
    obtain ⟨hqu, hqQ⟩ := mem_udivLe.mp hq'
    have hq1 : 1 ≤ q := pos_of_mem_udiv hqu
    have hqn : q ∉ udiv n := by
      intro h
      apply hqa
      rw [← hna]
      exact mem_udivLe.mpr ⟨h, hqQ⟩
    have hmin' : ∀ e ∈ udiv n, e ∉ udiv n' → q < e := by
      intro e he he'
      by_contra hle
      have heq : e ≤ q := not_lt.mp hle
      have hea : e ∈ a := by
        rw [← hna]
        exact mem_udivLe.mpr ⟨he, heq.trans hqQ⟩
      have heb : e ∉ b := by
        intro h
        rw [← hnb] at h
        exact he' (mem_udivLe.mp h).1
      have hqe : e = q := le_antisymm heq (hmin e hea heb)
      rw [hqe] at he
      exact hqn he
    have h1 := usig_sep_aux hr hqu hqn hmin'
    have h2 := hδ q hq1 hqQ
    linarith
  rcases Finset.mem_union.mp hqmem with h | h
  · right
    obtain ⟨hqa, hqb⟩ := Finset.mem_sdiff.mp h
    intro n n' hna hnb
    exact key b a _ hqa hqb
      (fun e heb hea => hqmin e (Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨heb, hea⟩))))
      n' n hnb hna
  · left
    obtain ⟨hqb, hqa⟩ := Finset.mem_sdiff.mp h
    exact key a b _ hqb hqa
      (fun e hea heb => hqmin e (Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hea, heb⟩))))

/-! ### The decomposition -/

/-- **Decomposition into classes.**  Let `r ≥ Q + 1` and let `C` be a set of positive integers.
The number of connected components of the closure of `σ*_{-r}(C)` is the sum, over the finite sets
`a ⊆ {0, …, Q}`, of the corresponding numbers for the classes
`{n ∈ C : the unitary divisors of n that are at most Q are the elements of a}`. -/
theorem usig_numComponents_eq_sum {Q : ℕ} {r : ℝ} (hr : 1 < r) (hQr : (Q : ℝ) + 1 ≤ r)
    (C : Set ℕ) :
    numComponents (closure (unitarySigma (-r) '' C)) =
      ∑ a ∈ (Finset.range (Q + 1)).powerset,
        numComponents (closure (unitarySigma (-r) '' {n | n ∈ C ∧ udivLe Q n = a})) := by
  obtain ⟨δ, hδ, h⟩ := exists_sep_const Q hQr
  refine numComponents_closure_image_eq_sum _ (udivLe Q) _ C
    (fun n _ => udivLe_mem_powerset Q n) hδ ?_
  intro a _ b _ hab
  rcases usig_class_sep hr h hab with h1 | h1
  · left
    intro n _ n' _ hna hnb
    exact h1 n n' hna hnb
  · right
    intro n _ n' _ hna hnb
    exact h1 n n' hna hnb

/-- A nonempty set has at least one connected component. -/
theorem one_le_numComponents_of_mem {K : Set ℝ} {x : ℝ} (hx : x ∈ K) : 1 ≤ numComponents K := by
  have h : SepIn K {x} := by
    refine ⟨fun y hy => ?_, fun y hy z hz hyz => ?_⟩
    · rw [Finset.mem_singleton.mp hy]
      exact hx
    · rw [Finset.mem_singleton.mp hy, Finset.mem_singleton.mp hz] at hyz
      exact absurd hyz (lt_irrefl _)
  simpa using h.card_le

/-- **Lower bound.**  If `r ≥ Q + 1` and `D` is a finite subset of `C` whose elements have pairwise
different sets of unitary divisors `≤ Q`, then the closure of `σ*_{-r}(C)` has at least `|D|`
connected components. -/
theorem card_le_numComponents_of_injOn {Q : ℕ} {r : ℝ} (hr : 1 < r) (hQr : (Q : ℝ) + 1 ≤ r)
    (C : Set ℕ) (D : Finset ℕ) (hD : ∀ d ∈ D, d ∈ C) (hinj : Set.InjOn (udivLe Q) D) :
    (D.card : ℕ∞) ≤ numComponents (closure (unitarySigma (-r) '' C)) := by
  classical
  rw [usig_numComponents_eq_sum hr hQr C]
  have hsub : D.image (udivLe Q) ⊆ (Finset.range (Q + 1)).powerset := by
    intro a ha
    obtain ⟨d, -, rfl⟩ := Finset.mem_image.mp ha
    exact udivLe_mem_powerset Q d
  calc (D.card : ℕ∞) = ((D.image (udivLe Q)).card : ℕ∞) := by
        rw [Finset.card_image_of_injOn hinj]
    _ = ∑ _a ∈ D.image (udivLe Q), (1 : ℕ∞) := by simp
    _ ≤ ∑ a ∈ D.image (udivLe Q),
          numComponents (closure (unitarySigma (-r) '' {n | n ∈ C ∧ udivLe Q n = a})) := by
        refine Finset.sum_le_sum fun a ha => ?_
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ha
        exact one_le_numComponents_of_mem (subset_closure ⟨d, ⟨hD d hd, rfl⟩, rfl⟩)
    _ ≤ _ := Finset.sum_le_sum_of_subset hsub

/-! ### The divisors of `lcm(1, …, Q)` -/

theorem pow_factorization_mem_udiv {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    p ^ n.factorization p ∈ udiv n := by
  rw [mem_udiv]
  exact ⟨⟨Nat.ordProj_dvd n p, hn⟩, (Nat.coprime_ordCompl hp hn).pow_left _⟩

theorem factorization_eq_of_pow_mem_udiv {n p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (h : p ^ e ∈ udiv n) : n.factorization p = e := by
  obtain ⟨⟨hdvd, hn⟩, hcop⟩ := mem_udiv.mp h
  have h1 : e ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn).mp hdvd
  have h2 : ¬ p ^ (e + 1) ∣ n := by
    intro hd
    have h3 : p ∣ n / p ^ e := by
      rw [pow_succ] at hd
      exact Nat.dvd_div_of_mul_dvd hd
    have h4 : p ∣ p ^ e := dvd_pow_self p he.ne'
    have h5 : p ∣ Nat.gcd (p ^ e) (n / p ^ e) := Nat.dvd_gcd h4 h3
    rw [Nat.Coprime.gcd_eq_one hcop] at h5
    exact hp.one_lt.ne' (Nat.dvd_one.mp h5)
  have h5 : ¬ (e + 1 ≤ n.factorization p) :=
    fun h => h2 ((hp.pow_dvd_iff_le_factorization hn).mpr h)
  omega

/-- The divisors of `lcm(1, …, Q)` have pairwise different sets of unitary divisors `≤ Q`. -/
theorem udivLe_injOn_divisors_lcmUpto (Q : ℕ) :
    Set.InjOn (udivLe Q) ((Nat.lcmUpto Q).divisors : Set ℕ) := by
  have key : ∀ d d' : ℕ, d ≠ 0 → d ∣ Nat.lcmUpto Q → udivLe Q d = udivLe Q d' →
      ∀ p : ℕ, p.Prime → 0 < d.factorization p → d'.factorization p = d.factorization p := by
    intro d d' hd0 hdL h p hp hpos
    have h1 := pow_factorization_mem_udiv hd0 hp
    have h2 : p ^ d.factorization p ≤ Q := by
      have h3 : p ^ d.factorization p ∣ Nat.lcmUpto Q := (Nat.ordProj_dvd d p).trans hdL
      have h4 : d.factorization p ≤ Nat.log p Q := by
        rw [← Nat.factorization_lcmUpto Q hp]
        exact (hp.pow_dvd_iff_le_factorization (Nat.lcmUpto_ne_zero Q)).mp h3
      have hQ0 : Q ≠ 0 := by
        intro hQ
        rw [hQ, Nat.log_zero_right] at h4
        omega
      exact (Nat.pow_le_pow_right hp.pos h4).trans (Nat.pow_log_le_self p hQ0)
    have h3 : p ^ d.factorization p ∈ udivLe Q d' := by
      rw [← h]
      exact mem_udivLe.mpr ⟨h1, h2⟩
    exact factorization_eq_of_pow_mem_udiv hp hpos (mem_udivLe.mp h3).1
  intro d hd d' hd' h
  have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  have hd0' : d' ≠ 0 := (Nat.pos_of_mem_divisors hd').ne'
  apply Nat.eq_of_factorization_eq hd0 hd0'
  intro p
  by_cases hp : p.Prime
  · rcases Nat.eq_zero_or_pos (d.factorization p) with h0 | hpos
    · rcases Nat.eq_zero_or_pos (d'.factorization p) with h0' | hpos'
      · rw [h0, h0']
      · have := key d' d hd0' (Nat.dvd_of_mem_divisors hd') h.symm p hp hpos'
        omega
    · exact (key d d' hd0 (Nat.dvd_of_mem_divisors hd) h p hp hpos).symm
  · rw [Nat.factorization_eq_zero_of_not_prime d hp, Nat.factorization_eq_zero_of_not_prime d' hp]

/-- **Lower bound for `N*`.**  For `r ≥ Q + 1` the number `N*(-r)` is at least the number of
divisors of `lcm(1, …, Q)`. -/
theorem card_divisors_lcmUpto_le_Nstar {Q : ℕ} {r : ℝ} (hr : 1 < r) (hQr : (Q : ℝ) + 1 ≤ r) :
    (((Nat.lcmUpto Q).divisors.card : ℕ) : ℕ∞) ≤ Nstar (-r) :=
  card_le_numComponents_of_injOn hr hQr {n | 0 < n} _
    (fun _ hd => Nat.pos_of_mem_divisors hd) (udivLe_injOn_divisors_lcmUpto Q)

/-- The number of divisors of `lcm(1, …, Q)` is `∏_{p ≤ Q} (1 + ⌊log_p Q⌋)`. -/
theorem card_divisors_lcmUpto (Q : ℕ) :
    (Nat.lcmUpto Q).divisors.card = ∏ p ∈ Nat.primesLE Q, (Nat.log p Q + 1) := by
  rw [Nat.card_divisors (Nat.lcmUpto_ne_zero Q), Nat.primeFactors_lcmUpto]
  exact Finset.prod_congr rfl fun p hp => by
    rw [Nat.factorization_lcmUpto Q (Nat.mem_primesLE.mp hp).2]

/-- `d(lcm(1, …, Q)) ≥ 2^π(Q)`. -/
theorem two_pow_primeCounting_le_card (Q : ℕ) :
    2 ^ Nat.primeCounting Q ≤ (Nat.lcmUpto Q).divisors.card := by
  rw [card_divisors_lcmUpto, ← Nat.primesLE_card_eq_primeCounting, ← Finset.prod_const]
  refine Finset.prod_le_prod fun p hp => ?_
  obtain ⟨hpQ, hpp⟩ := Nat.mem_primesLE.mp hp
  have : 0 < Nat.log p Q := Nat.log_pos hpp.one_lt hpQ
  omega

/-- **Exponential lower bound**: `N*(-r) ≥ 2^π(Q)` for `r ≥ Q + 1`. -/
theorem two_pow_primeCounting_le_Nstar {Q : ℕ} {r : ℝ} (hr : 1 < r) (hQr : (Q : ℝ) + 1 ≤ r) :
    ((2 ^ Nat.primeCounting Q : ℕ) : ℕ∞) ≤ Nstar (-r) :=
  (Nat.cast_le.mpr (two_pow_primeCounting_le_card Q)).trans
    (card_divisors_lcmUpto_le_Nstar hr hQr)

/-- `N*(-r) ≥ Q` for `r ≥ 2^Q + 1`; in particular `N*(-r) → ∞` as `r → ∞`. -/
theorem le_Nstar_of_two_pow {Q : ℕ} {r : ℝ} (hQr : (2 : ℝ) ^ Q + 1 ≤ r) :
    (Q : ℕ∞) ≤ Nstar (-r) := by
  classical
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ Q := one_le_pow₀ (by norm_num)
  have hr : 1 < r := by linarith
  have hQr' : ((2 ^ Q : ℕ) : ℝ) + 1 ≤ r := by push_cast; exact hQr
  -- the powers `2^1, …, 2^Q` lie in different classes
  have hinj : Set.InjOn (udivLe (2 ^ Q))
      (((Finset.Icc 1 Q).image (fun j => 2 ^ j) : Finset ℕ) : Set ℕ) := by
    intro d hd d' hd' h
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hd'
    have hj1 := Finset.mem_Icc.mp hj
    have hj1' := Finset.mem_Icc.mp hj'
    have h1 : 2 ^ j ∈ udivLe (2 ^ Q) (2 ^ j) := by
      rw [mem_udivLe, mem_udiv]
      refine ⟨⟨⟨dvd_refl _, by positivity⟩, ?_⟩, Nat.pow_le_pow_right (by norm_num) hj1.2⟩
      rw [Nat.div_self (by positivity)]
      exact Nat.coprime_one_right _
    rw [h] at h1
    have h3 := factorization_eq_of_pow_mem_udiv Nat.prime_two (by omega) (mem_udivLe.mp h1).1
    rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same] at h3
    rw [h3]
  have hcard : ((Finset.Icc 1 Q).image (fun j => 2 ^ j) : Finset ℕ).card = Q := by
    rw [Finset.card_image_of_injective _ (Nat.pow_right_injective (le_refl 2)), Nat.card_Icc]
    omega
  have h := card_le_numComponents_of_injOn hr hQr' {n | 0 < n} _
    (fun d hd => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hd
      exact Nat.pos_of_ne_zero (by positivity)) hinj
  rw [hcard] at h
  exact h

end DivRanges
