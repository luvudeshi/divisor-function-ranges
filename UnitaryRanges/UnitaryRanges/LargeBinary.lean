/-
Products of factors `1 + q^t` over the finite subsets of a set of integers.

Let `Λ` be a set of positive integers such that the products `∏_{q ∈ F} q` over the finite subsets
`F` of `Λ` are pairwise different (`ProdInj Λ`).  For a real number `t` let `binRange Λ t` be the
set of the numbers `binVal t F = ∏_{q ∈ F} (1 + q^t)`, where `F` runs over the finite subsets of
`Λ`, and let `Nbin Λ t` be the number of connected components of its closure.  For the set of all
primes, `binRange Λ t` is the set of the values of `σ*_t` at the squarefree integers
(`binRange_primes`); for the set of the numbers `p^(2^j)` it is the range of the infinitary divisor
function (`LargeInfinitary.lean`).

* `sum_subProds`: `binVal t F` is the sum of `d^t` over the products `d` of the subsets of `F`.
* `Nbin_eq_two_pow_mul`: for an integer `Q` and `r ≥ Q + 1`,
  `Nbin Λ (-r) = 2^(binCount Λ Q) * Nbin (binAbove Λ Q) (-r)`, where `binCount Λ Q` is the number
  of the elements of `Λ` that are at most `Q` and `binAbove Λ Q` is the set of the others.
* `Nbin_le_two_pow`: if `Λ` contains all primes, `P ≥ 3042` and `4^r ≤ 2P`, then
  `Nbin Λ (-r) ≤ 2^(binCount Λ P)`.
* `Nbin_eq_one`, `Nbin_eq_top`: if `Λ` contains all primes, then `Nbin Λ t = 1` for `-1 ≤ t < 0`
  and `Nbin Λ t = ⊤` for `t ≥ 0`.
* `Nbin_value_le_of_not_dvd`, `finite_Nbin_values_not_dvd`, `exists_odd_not_Nbin_value`,
  `Nbin_values_density_zero`: the corresponding statements on the set of the values of `Nbin Λ`.
-/
import UnitaryRanges.LargeSquarefree

namespace DivRanges

open Set

/-! ### Definitions and first properties -/

/-- The product of the numbers `1 + q^t` over the elements `q` of `F`. -/
noncomputable def binVal (t : ℝ) (F : Finset ℕ) : ℝ := ∏ q ∈ F, (1 + (q : ℝ) ^ t)

/-- The set of the numbers `binVal t F`, where `F` runs over the finite subsets of `Λ`. -/
noncomputable def binRange (Λ : Set ℕ) (t : ℝ) : Set ℝ :=
  binVal t '' {F : Finset ℕ | ∀ q ∈ F, q ∈ Λ}

/-- The number of connected components of the closure of `binRange Λ t`. -/
noncomputable def Nbin (Λ : Set ℕ) (t : ℝ) : ℕ∞ := numComponents (closure (binRange Λ t))

/-- The finite subsets of `Λ` have pairwise different products. -/
def ProdInj (Λ : Set ℕ) : Prop :=
  ∀ F G : Finset ℕ, (∀ q ∈ F, q ∈ Λ) → (∀ q ∈ G, q ∈ Λ) → ∏ q ∈ F, q = ∏ q ∈ G, q → F = G

/-- The elements of `Λ` that are larger than `Q`. -/
def binAbove (Λ : Set ℕ) (Q : ℕ) : Set ℕ := {q | q ∈ Λ ∧ Q < q}

open Classical in
/-- The elements of `Λ` that are at most `Q`. -/
noncomputable def binLe (Λ : Set ℕ) (Q : ℕ) : Finset ℕ := (Finset.range (Q + 1)).filter (· ∈ Λ)

/-- The number of the elements of `Λ` that are at most `Q`. -/
noncomputable def binCount (Λ : Set ℕ) (Q : ℕ) : ℕ := (binLe Λ Q).card

open Classical in
theorem mem_binLe {Λ : Set ℕ} {Q q : ℕ} : q ∈ binLe Λ Q ↔ q ∈ Λ ∧ q ≤ Q := by
  unfold binLe
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, h1⟩

/-- `binCount Λ Q` is the number of the elements of `Λ` that are at most `Q`. -/
theorem binCount_eq_ncard (Λ : Set ℕ) (Q : ℕ) :
    binCount Λ Q = {q : ℕ | q ∈ Λ ∧ q ≤ Q}.ncard := by
  have h : {q : ℕ | q ∈ Λ ∧ q ≤ Q} = ↑(binLe Λ Q) := by
    ext q
    rw [Finset.mem_coe, mem_binLe]
    rfl
  rw [h, Set.ncard_coe_finset]
  rfl

theorem ProdInj.mono {Λ Λ' : Set ℕ} (h : ProdInj Λ) (hsub : Λ' ⊆ Λ) : ProdInj Λ' :=
  fun F G hF hG => h F G (fun q hq => hsub (hF q hq)) (fun q hq => hsub (hG q hq))

theorem binVal_empty (t : ℝ) : binVal t ∅ = 1 := by simp [binVal]

theorem one_le_one_add_rpow (t : ℝ) (q : ℕ) : (1 : ℝ) ≤ 1 + (q : ℝ) ^ t := by
  have := Real.rpow_nonneg (Nat.cast_nonneg q) t
  linarith

theorem one_le_binVal (t : ℝ) (F : Finset ℕ) : 1 ≤ binVal t F := by
  unfold binVal
  calc (1 : ℝ) = ∏ _q ∈ F, (1 : ℝ) := by simp
    _ ≤ ∏ q ∈ F, (1 + (q : ℝ) ^ t) :=
        Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun q _ => one_le_one_add_rpow t q

theorem binVal_pos (t : ℝ) (F : Finset ℕ) : 0 < binVal t F :=
  lt_of_lt_of_le one_pos (one_le_binVal t F)

theorem binVal_union {F G : Finset ℕ} (h : Disjoint F G) (t : ℝ) :
    binVal t (F ∪ G) = binVal t F * binVal t G :=
  Finset.prod_union h

theorem binVal_insert {a : ℕ} {F : Finset ℕ} (h : a ∉ F) (t : ℝ) :
    binVal t (insert a F) = (1 + (a : ℝ) ^ t) * binVal t F :=
  Finset.prod_insert h

theorem binVal_mono {F G : Finset ℕ} (h : F ⊆ G) (t : ℝ) : binVal t F ≤ binVal t G := by
  have e : binVal t (G \ F) * binVal t F = binVal t G := Finset.prod_sdiff h
  rw [← e]
  exact le_mul_of_one_le_left (binVal_pos t F).le (one_le_binVal t (G \ F))

theorem one_le_Nbin (Λ : Set ℕ) (t : ℝ) : 1 ≤ Nbin Λ t :=
  one_le_numComponents_of_mem
    (subset_closure ⟨∅, fun _ hq => absurd hq (Finset.notMem_empty _), binVal_empty t⟩)

/-! ### The sum over the products of the subsets -/

/-- The products of the subsets of `F`. -/
def subProds (F : Finset ℕ) : Finset ℕ := F.powerset.image fun B => ∏ q ∈ B, q

theorem mem_subProds {F : Finset ℕ} {d : ℕ} : d ∈ subProds F ↔ ∃ B ⊆ F, ∏ q ∈ B, q = d := by
  unfold subProds
  rw [Finset.mem_image]
  constructor
  · rintro ⟨B, hB, h⟩
    exact ⟨B, Finset.mem_powerset.mp hB, h⟩
  · rintro ⟨B, hB, h⟩
    exact ⟨B, Finset.mem_powerset.mpr hB, h⟩

/-- If the finite subsets of `Λ` have pairwise different products and `F ⊆ Λ`, then
`∏_{q ∈ F} (1 + q^t)` is the sum of `d^t` over the products `d` of the subsets of `F`. -/
theorem sum_subProds {Λ : Set ℕ} (hΛ : ProdInj Λ) {F : Finset ℕ} (hF : ∀ q ∈ F, q ∈ Λ) (t : ℝ) :
    ∑ d ∈ subProds F, (d : ℝ) ^ t = binVal t F := by
  unfold subProds binVal
  rw [Finset.sum_image, Finset.prod_one_add]
  · refine Finset.sum_congr rfl fun B _ => ?_
    rw [Nat.cast_prod]
    exact (Real.finsetProd_rpow B _ (fun q _ => Nat.cast_nonneg q) t).symm
  · intro B hB B' hB' h
    exact hΛ B B' (fun q hq => hF q (Finset.mem_powerset.mp hB hq))
      (fun q hq => hF q (Finset.mem_powerset.mp hB' hq)) h

/-- If the finite subsets of `Λ` have pairwise different products, then an element `q` of `Λ` is
the product of a subset of `F ⊆ Λ` only if it belongs to `F`. -/
theorem mem_subProds_iff {Λ : Set ℕ} (hΛ : ProdInj Λ) {F : Finset ℕ} (hF : ∀ q ∈ F, q ∈ Λ)
    {q : ℕ} (hq : q ∈ Λ) : q ∈ subProds F ↔ q ∈ F := by
  constructor
  · intro h
    obtain ⟨B, hBF, hBq⟩ := mem_subProds.mp h
    have hB : B = {q} := by
      refine hΛ B {q} (fun x hx => hF x (hBF hx)) (fun x hx => ?_) ?_
      · rw [Finset.mem_singleton.mp hx]
        exact hq
      · rw [hBq, Finset.prod_singleton]
    exact hBF (by rw [hB]; exact Finset.mem_singleton_self q)
  · intro h
    exact mem_subProds.mpr ⟨{q}, Finset.singleton_subset_iff.mpr h, Finset.prod_singleton _ _⟩

/-! ### Separation -/

/-- Let `A` and `B` be finite sets of integers.  If `q` belongs to `B` but not to `A`, and every
element of `A` that does not belong to `B` is larger than `q`, then
`∑_{d ∈ B} d^(-r) - ∑_{d ∈ A} d^(-r) ≥ q^(-r) - tailB q r`. -/
theorem sum_rpow_sep_aux {r : ℝ} (hr : 1 < r) {A B : Finset ℕ} {q : ℕ} (hq : q ∈ B) (hqA : q ∉ A)
    (hmin : ∀ e ∈ A, e ∉ B → q < e) :
    ∑ d ∈ A, (d : ℝ) ^ (-r) + ((q : ℝ) ^ (-r) - tailB q r) ≤ ∑ d ∈ B, (d : ℝ) ^ (-r) := by
  classical
  have h1 : ∑ d ∈ A.filter (fun d => d ∈ B), (d : ℝ) ^ (-r) +
      ∑ d ∈ A.filter (fun d => ¬ d ∈ B), (d : ℝ) ^ (-r) = ∑ d ∈ A, (d : ℝ) ^ (-r) :=
    Finset.sum_filter_add_sum_filter_not A (fun d => d ∈ B) _
  have h2 : ∑ d ∈ B.filter (fun d => d ∈ A), (d : ℝ) ^ (-r) +
      ∑ d ∈ B.filter (fun d => ¬ d ∈ A), (d : ℝ) ^ (-r) = ∑ d ∈ B, (d : ℝ) ^ (-r) :=
    Finset.sum_filter_add_sum_filter_not B (fun d => d ∈ A) _
  have h3 : ∑ d ∈ A.filter (fun d => ¬ d ∈ B), (d : ℝ) ^ (-r) ≤ tailB q r :=
    sum_rpow_le_tailB hr _ fun m hm =>
      hmin m (Finset.mem_filter.mp hm).1 (Finset.mem_filter.mp hm).2
  have h4 : (q : ℝ) ^ (-r) ≤ ∑ d ∈ B.filter (fun d => ¬ d ∈ A), (d : ℝ) ^ (-r) :=
    Finset.single_le_sum (f := fun d : ℕ => (d : ℝ) ^ (-r))
      (fun d _ => Real.rpow_nonneg (Nat.cast_nonneg d) _) (Finset.mem_filter.mpr ⟨hq, hqA⟩)
  have h5 : A.filter (fun d => d ∈ B) = B.filter (fun d => d ∈ A) := by
    ext d
    simp only [Finset.mem_filter]
    tauto
  rw [h5] at h1
  linarith

/-- Two different classes are separated, in an order which depends only on the classes.  The class
of a finite subset `F` of `Λ` is the set of the elements of `F` that are at most `Q`. -/
theorem binVal_class_sep {Λ : Set ℕ} (hΛ : ProdInj Λ) (h0 : ∀ q ∈ Λ, 0 < q) {Q : ℕ} {r : ℝ}
    (hr : 1 < r) {δ : ℝ} (hδ : ∀ q : ℕ, 1 ≤ q → q ≤ Q → tailB q r + δ ≤ (q : ℝ) ^ (-r))
    {a b : Finset ℕ} (hab : a ≠ b) :
    (∀ F F' : Finset ℕ, (∀ q ∈ F, q ∈ Λ) → (∀ q ∈ F', q ∈ Λ) →
        F.filter (· ≤ Q) = a → F'.filter (· ≤ Q) = b → binVal (-r) F + δ ≤ binVal (-r) F') ∨
    (∀ F F' : Finset ℕ, (∀ q ∈ F, q ∈ Λ) → (∀ q ∈ F', q ∈ Λ) →
        F.filter (· ≤ Q) = a → F'.filter (· ≤ Q) = b → binVal (-r) F' + δ ≤ binVal (-r) F) := by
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
      ∀ F F' : Finset ℕ, (∀ q ∈ F, q ∈ Λ) → (∀ q ∈ F', q ∈ Λ) →
        F.filter (· ≤ Q) = a → F'.filter (· ≤ Q) = b → binVal (-r) F + δ ≤ binVal (-r) F' := by
    intro a b q hqb hqa hmin F F' hF hF' hFa hFb
    have hq' : q ∈ F'.filter (· ≤ Q) := by rw [hFb]; exact hqb
    obtain ⟨hqF', hqQ⟩ := Finset.mem_filter.mp hq'
    have hq1 : 1 ≤ q := h0 q (hF' q hqF')
    have hqF : q ∉ F := by
      intro h
      apply hqa
      rw [← hFa]
      exact Finset.mem_filter.mpr ⟨h, hqQ⟩
    -- `q` is the product of a subset of `F'`, but not of a subset of `F`
    have hqB : q ∈ subProds F' := (mem_subProds_iff hΛ hF' (hF' q hqF')).mpr hqF'
    have hqA : q ∉ subProds F := fun h => hqF ((mem_subProds_iff hΛ hF (hF' q hqF')).mp h)
    -- the products of the subsets of `F` that are not such products for `F'` exceed `q`
    have hmin' : ∀ e ∈ subProds F, e ∉ subProds F' → q < e := by
      intro e he he'
      obtain ⟨B, hBF, hBe⟩ := mem_subProds.mp he
      have hnot : ¬ B ⊆ F' := fun hsub => he' (mem_subProds.mpr ⟨B, hsub, hBe⟩)
      obtain ⟨x, hxB, hxF'⟩ := Finset.not_subset.mp hnot
      have hxF : x ∈ F := hBF hxB
      have hqx : q < x := by
        rcases Nat.lt_or_ge Q x with hx | hx
        · exact lt_of_le_of_lt hqQ hx
        · have hxa : x ∈ a := by
            rw [← hFa]
            exact Finset.mem_filter.mpr ⟨hxF, hx⟩
          have hxb : x ∉ b := by
            intro h
            rw [← hFb] at h
            exact hxF' (Finset.mem_filter.mp h).1
          have hle := hmin x hxa hxb
          have hneq : q ≠ x := by
            intro h
            rw [h] at hqF
            exact hqF hxF
          omega
      have hpos : 0 < ∏ y ∈ B, y := Finset.prod_pos fun y hy => h0 y (hF y (hBF hy))
      have hxe : x ≤ e := by
        rw [← hBe]
        exact Nat.le_of_dvd hpos (Finset.dvd_prod_of_mem _ hxB)
      omega
    have h1 := sum_rpow_sep_aux hr hqB hqA hmin'
    rw [sum_subProds hΛ hF, sum_subProds hΛ hF'] at h1
    have h2 := hδ q hq1 hqQ
    linarith
  rcases Finset.mem_union.mp hqmem with h | h
  · right
    obtain ⟨hqa, hqb⟩ := Finset.mem_sdiff.mp h
    intro F F' hF hF' hFa hFb
    exact key b a _ hqa hqb
      (fun e heb hea => hqmin e (Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨heb, hea⟩))))
      F' F hF' hF hFb hFa
  · left
    obtain ⟨hqb, hqa⟩ := Finset.mem_sdiff.mp h
    exact key a b _ hqb hqa
      (fun e hea heb => hqmin e (Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hea, heb⟩))))

/-- For `r ≥ Q + 1` there is a constant `δ > 0` that separates any two different classes. -/
theorem exists_binVal_class_sep {Λ : Set ℕ} (hΛ : ProdInj Λ) (h0 : ∀ q ∈ Λ, 0 < q) {Q : ℕ}
    {r : ℝ} (hr : 1 < r) (hQr : (Q : ℝ) + 1 ≤ r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a b : Finset ℕ, a ≠ b →
      (∀ F F' : Finset ℕ, (∀ q ∈ F, q ∈ Λ) → (∀ q ∈ F', q ∈ Λ) →
          F.filter (· ≤ Q) = a → F'.filter (· ≤ Q) = b → binVal (-r) F + δ ≤ binVal (-r) F') ∨
      (∀ F F' : Finset ℕ, (∀ q ∈ F, q ∈ Λ) → (∀ q ∈ F', q ∈ Λ) →
          F.filter (· ≤ Q) = a → F'.filter (· ≤ Q) = b → binVal (-r) F' + δ ≤ binVal (-r) F) := by
  obtain ⟨δ, hδ, h⟩ := exists_sep_const Q hQr
  exact ⟨δ, hδ, fun a b hab => binVal_class_sep hΛ h0 hr h hab⟩

/-! ### The classes -/

/-- The set `binRange Λ t` is the union of `2^(binCount Λ Q)` homothetic copies of
`binRange (binAbove Λ Q) t`, one for each set `T` of elements of `Λ` that are at most `Q`. -/
theorem binRange_eq_biUnion (Λ : Set ℕ) (Q : ℕ) (t : ℝ) :
    binRange Λ t = ⋃ T ∈ (binLe Λ Q).powerset,
      (fun x => binVal t T * x) '' binRange (binAbove Λ Q) t := by
  ext x
  constructor
  · rintro ⟨F, hF, rfl⟩
    refine Set.mem_iUnion₂.mpr ⟨F.filter (· ≤ Q), ?_,
      binVal t (F.filter (fun q => ¬ q ≤ Q)), ⟨_, ?_, rfl⟩, ?_⟩
    · rw [Finset.mem_powerset]
      intro q hq
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
      exact mem_binLe.mpr ⟨hF q h1, h2⟩
    · intro q hq
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
      exact ⟨hF q h1, not_le.mp h2⟩
    · exact Finset.prod_filter_mul_prod_filter_not F (· ≤ Q) _
  · intro hx
    obtain ⟨T, hT, y, ⟨G, hG, rfl⟩, rfl⟩ := Set.mem_iUnion₂.mp hx
    have hT' : ∀ q ∈ T, q ∈ Λ ∧ q ≤ Q := fun q hq => mem_binLe.mp (Finset.mem_powerset.mp hT hq)
    refine ⟨T ∪ G, ?_, ?_⟩
    · intro q hq
      rcases Finset.mem_union.mp hq with h | h
      · exact (hT' q h).1
      · exact (hG q h).1
    · exact binVal_union (Finset.disjoint_left.mpr fun q hqT hqG =>
        absurd (hG q hqG).2 (not_lt.mpr (hT' q hqT).2)) t

/-- Every element of the copy that belongs to `T` is the value of a finite subset `F` of `Λ` such
that `T` is the set of the elements of `F` that are at most `Q`. -/
theorem exists_of_mem_bin_piece {Λ : Set ℕ} {Q : ℕ} {T : Finset ℕ}
    (hT : T ∈ (binLe Λ Q).powerset) {t x : ℝ}
    (hx : x ∈ (fun x => binVal t T * x) '' binRange (binAbove Λ Q) t) :
    ∃ F : Finset ℕ, (∀ q ∈ F, q ∈ Λ) ∧ F.filter (· ≤ Q) = T ∧ binVal t F = x := by
  have hT' : ∀ q ∈ T, q ∈ Λ ∧ q ≤ Q := fun q hq => mem_binLe.mp (Finset.mem_powerset.mp hT hq)
  obtain ⟨y, ⟨G, hG, rfl⟩, rfl⟩ := hx
  refine ⟨T ∪ G, ?_, ?_, ?_⟩
  · intro q hq
    rcases Finset.mem_union.mp hq with h | h
    · exact (hT' q h).1
    · exact (hG q h).1
  · ext q
    rw [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨h | h, hqQ⟩
      · exact h
      · exact absurd (hG q h).2 (not_lt.mpr hqQ)
    · intro h
      exact ⟨Or.inl h, (hT' q h).2⟩
  · exact binVal_union (Finset.disjoint_left.mpr fun q hqT hqG =>
      absurd (hG q hqG).2 (not_lt.mpr (hT' q hqT).2)) t

/-- **The doubling theorem.**  Let `Λ` be a set of positive integers whose finite subsets have
pairwise different products, let `Q` be an integer and `r ≥ Q + 1`.  Then the number of connected
components of the closure of `binRange Λ (-r)` is `2^(binCount Λ Q)` times the corresponding
number for the set of the elements of `Λ` that are larger than `Q`. -/
theorem Nbin_eq_two_pow_mul {Λ : Set ℕ} (hΛ : ProdInj Λ) (h0 : ∀ q ∈ Λ, 0 < q) {Q : ℕ} {r : ℝ}
    (hr : 1 < r) (hQr : (Q : ℝ) + 1 ≤ r) :
    Nbin Λ (-r) = 2 ^ binCount Λ Q * Nbin (binAbove Λ Q) (-r) := by
  obtain ⟨δ, hδ, h⟩ := exists_sep_const Q hQr
  have key : Nbin Λ (-r) = ∑ T ∈ (binLe Λ Q).powerset,
      numComponents (closure ((fun x => binVal (-r) T * x) '' binRange (binAbove Λ Q) (-r))) := by
    unfold Nbin
    rw [binRange_eq_biUnion Λ Q (-r), Finset.closure_biUnion]
    refine numComponents_biUnion_eq_sum _ _ hδ fun T hT T' hT' hne => ?_
    rcases binVal_class_sep hΛ h0 hr h hne with h1 | h1
    · left
      apply closure_add_le
      intro x hx y hy
      obtain ⟨F, hF, hFT, rfl⟩ := exists_of_mem_bin_piece hT hx
      obtain ⟨F', hF', hFT', rfl⟩ := exists_of_mem_bin_piece hT' hy
      exact h1 F F' hF hF' hFT hFT'
    · right
      intro x hx y hy
      refine closure_add_le ?_ y hy x hx
      intro y hy x hx
      obtain ⟨F, hF, hFT, rfl⟩ := exists_of_mem_bin_piece hT hx
      obtain ⟨F', hF', hFT', rfl⟩ := exists_of_mem_bin_piece hT' hy
      exact h1 F F' hF hF' hFT hFT'
  rw [key]
  calc ∑ T ∈ (binLe Λ Q).powerset,
        numComponents (closure ((fun x => binVal (-r) T * x) '' binRange (binAbove Λ Q) (-r)))
      = ∑ _T ∈ (binLe Λ Q).powerset, Nbin (binAbove Λ Q) (-r) :=
        Finset.sum_congr rfl fun T _ => by
          rw [closure_image_mul _ (binVal_pos _ T).ne', numComponents_image_mul _ (binVal_pos _ T)]
          rfl
    _ = 2 ^ binCount Λ Q * Nbin (binAbove Λ Q) (-r) := by
        rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        rfl

/-- A lower bound: `Nbin Λ (-r) ≥ 2^(binCount Λ Q)` for `r ≥ Q + 1`. -/
theorem two_pow_binCount_le_Nbin {Λ : Set ℕ} (hΛ : ProdInj Λ) (h0 : ∀ q ∈ Λ, 0 < q) {Q : ℕ}
    {r : ℝ} (hr : 1 < r) (hQr : (Q : ℝ) + 1 ≤ r) : 2 ^ binCount Λ Q ≤ Nbin Λ (-r) := by
  rw [Nbin_eq_two_pow_mul hΛ h0 hr hQr]
  calc (2 : ℕ∞) ^ binCount Λ Q = 2 ^ binCount Λ Q * 1 := (mul_one _).symm
    _ ≤ 2 ^ binCount Λ Q * Nbin (binAbove Λ Q) (-r) :=
        mul_le_mul_of_nonneg_left (one_le_Nbin _ _) zero_le

/-- If `Nbin Λ (-r)` is the natural number `m` and `r ≥ Q + 1`, then `2^(binCount Λ Q)` divides
`m`. -/
theorem two_pow_binCount_dvd {Λ : Set ℕ} (hΛ : ProdInj Λ) (h0 : ∀ q ∈ Λ, 0 < q) {Q m : ℕ} {r : ℝ}
    (hr : 1 < r) (hQr : (Q : ℝ) + 1 ≤ r) (hm : Nbin Λ (-r) = m) : 2 ^ binCount Λ Q ∣ m := by
  rw [Nbin_eq_two_pow_mul hΛ h0 hr hQr] at hm
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℕ∞) = Nbin (binAbove Λ Q) (-r) := by
    refine ENat.ne_top_iff_exists.mp fun htop => ?_
    rw [htop, ENat.mul_top (pow_ne_zero _ two_ne_zero)] at hm
    exact ENat.top_ne_natCast m hm
  rw [← hj] at hm
  refine ⟨j, ?_⟩
  exact_mod_cast hm.symm

/-! ### The upper bound -/

theorem binVal_le_exp_sum (t : ℝ) (F : Finset ℕ) :
    binVal t F ≤ Real.exp (∑ q ∈ F, (q : ℝ) ^ t) := by
  unfold binVal
  rw [Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun q _ => ?_) fun q _ => ?_
  · have := Real.rpow_nonneg (Nat.cast_nonneg q) t
    linarith
  · have := Real.add_one_le_exp ((q : ℝ) ^ t)
    linarith

/-- The products over finite sets of large integers are close to `1`. -/
theorem binVal_tail_small {r : ℝ} (hr : 1 < r) {ρ : ℝ} (hρ : 1 < ρ) :
    ∃ M : ℕ, ∀ G : Finset ℕ, (∀ q ∈ G, M < q) → binVal (-r) G ≤ ρ := by
  have hsum : Summable (fun k : ℕ => (k : ℝ) ^ (-r)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hlog : 0 < Real.log ρ := Real.log_pos hρ
  -- the tails `∑_{k ≥ M} k^(-r)` of the convergent series tend to `0`
  have htend := tendsto_sum_nat_add (fun k : ℕ => (k : ℝ) ^ (-r))
  obtain ⟨M, hM⟩ := ((tendsto_order.1 htend).2 _ hlog).exists
  refine ⟨M, fun G hG => ?_⟩
  have hsumM : Summable (fun k : ℕ => ((k + M : ℕ) : ℝ) ^ (-r)) :=
    (summable_nat_add_iff M).mpr hsum
  have hinj : Set.InjOn (fun p : ℕ => p - M) (G : Set ℕ) := by
    intro a ha b hb hab
    have ha' := hG a ha
    have hb' := hG b hb
    simp only at hab
    omega
  have h2 : ∑ p ∈ G, (p : ℝ) ^ (-r) ≤ ∑' k : ℕ, ((k + M : ℕ) : ℝ) ^ (-r) := by
    calc ∑ p ∈ G, (p : ℝ) ^ (-r)
        = ∑ p ∈ G, (((p - M) + M : ℕ) : ℝ) ^ (-r) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [Nat.sub_add_cancel (hG p hp).le]
      _ = ∑ k ∈ G.image (fun p : ℕ => p - M), ((k + M : ℕ) : ℝ) ^ (-r) := by
          rw [Finset.sum_image hinj]
      _ ≤ ∑' k : ℕ, ((k + M : ℕ) : ℝ) ^ (-r) :=
          hsumM.sum_le_tsum _ (fun i _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  calc binVal (-r) G ≤ Real.exp (∑ p ∈ G, (p : ℝ) ^ (-r)) := binVal_le_exp_sum _ G
    _ ≤ Real.exp (Real.log ρ) := Real.exp_le_exp.mpr (h2.trans hM.le)
    _ = ρ := Real.exp_log (by linarith)

/-- Density of the values of the finite sets of elements `> k` of `Λ` below any such value, by
downward induction on `k`. -/
theorem binVal_dense_aux {Λ : Set ℕ} {r : ℝ} {P : ℕ}
    (hK : ∀ q ∈ Λ, P < q → ∃ G : Finset ℕ, (∀ q' ∈ G, q' ∈ Λ ∧ q < q') ∧
      1 + (q : ℝ) ^ (-r) ≤ binVal (-r) G)
    {ρ : ℝ} {M : ℕ} (hM : ∀ G : Finset ℕ, (∀ q ∈ G, M < q) → binVal (-r) G ≤ ρ) :
    ∀ j k : ℕ, k + j = M → P ≤ k → ∀ v : ℝ, 1 ≤ v →
      (∃ G₀ : Finset ℕ, (∀ q ∈ G₀, q ∈ Λ ∧ k < q) ∧ v ≤ binVal (-r) G₀) →
      ∃ G : Finset ℕ, (∀ q ∈ G, q ∈ Λ ∧ k < q) ∧ binVal (-r) G ≤ v ∧ v ≤ binVal (-r) G * ρ := by
  intro j
  induction j with
  | zero =>
    rintro k hk - v hv ⟨G₀, hG₀, hvG⟩
    refine ⟨∅, fun q hq => absurd hq (Finset.notMem_empty q), ?_, ?_⟩
    · rw [binVal_empty]
      exact hv
    · rw [binVal_empty, one_mul]
      refine hvG.trans (hM G₀ fun q hq => ?_)
      have := (hG₀ q hq).2
      omega
  | succ j ih =>
    rintro k hk hPk v hv ⟨G₀, hG₀, hvG⟩
    have ih' := ih (k + 1) (by omega) (by omega)
    by_cases hmem : k + 1 ∈ Λ
    · have hw1 : (1 : ℝ) ≤ 1 + ((k + 1 : ℕ) : ℝ) ^ (-r) := one_le_one_add_rpow (-r) (k + 1)
      have hw0 : (0 : ℝ) < 1 + ((k + 1 : ℕ) : ℝ) ^ (-r) := by linarith
      rcases le_or_gt (1 + ((k + 1 : ℕ) : ℝ) ^ (-r)) v with hwv | hvw
      · -- the element `k + 1` is used
        have hG₀' : ∀ q ∈ G₀.erase (k + 1), q ∈ Λ ∧ k + 1 < q := by
          intro q hq
          obtain ⟨hne, hq'⟩ := Finset.mem_erase.mp hq
          have := (hG₀ q hq').2
          exact ⟨(hG₀ q hq').1, by omega⟩
        have hle : binVal (-r) G₀ ≤
            (1 + ((k + 1 : ℕ) : ℝ) ^ (-r)) * binVal (-r) (G₀.erase (k + 1)) := by
          by_cases hin : k + 1 ∈ G₀
          · exact (Finset.mul_prod_erase G₀ (fun q : ℕ => 1 + (q : ℝ) ^ (-r)) hin).symm.le
          · rw [Finset.erase_eq_of_notMem hin]
            exact le_mul_of_one_le_left (binVal_pos _ _).le hw1
        have hv' : 1 ≤ v / (1 + ((k + 1 : ℕ) : ℝ) ^ (-r)) := (one_le_div hw0).mpr hwv
        have hv'' : v / (1 + ((k + 1 : ℕ) : ℝ) ^ (-r)) ≤ binVal (-r) (G₀.erase (k + 1)) := by
          rw [div_le_iff₀ hw0]
          calc v ≤ binVal (-r) G₀ := hvG
            _ ≤ (1 + ((k + 1 : ℕ) : ℝ) ^ (-r)) * binVal (-r) (G₀.erase (k + 1)) := hle
            _ = binVal (-r) (G₀.erase (k + 1)) * (1 + ((k + 1 : ℕ) : ℝ) ^ (-r)) := mul_comm _ _
        obtain ⟨G, hG, h1, h2⟩ := ih' _ hv' ⟨_, hG₀', hv''⟩
        have hnot : k + 1 ∉ G := fun h => by
          have := (hG _ h).2
          omega
        refine ⟨insert (k + 1) G, ?_, ?_, ?_⟩
        · intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hq'
          · exact ⟨hmem, by omega⟩
          · have := (hG q hq').2
            exact ⟨(hG q hq').1, by omega⟩
        · rw [binVal_insert hnot]
          calc (1 + ((k + 1 : ℕ) : ℝ) ^ (-r)) * binVal (-r) G
              ≤ (1 + ((k + 1 : ℕ) : ℝ) ^ (-r)) * (v / (1 + ((k + 1 : ℕ) : ℝ) ^ (-r))) :=
                mul_le_mul_of_nonneg_left h1 hw0.le
            _ = v := mul_div_cancel₀ v hw0.ne'
        · rw [binVal_insert hnot]
          calc v = (1 + ((k + 1 : ℕ) : ℝ) ^ (-r)) * (v / (1 + ((k + 1 : ℕ) : ℝ) ^ (-r))) :=
                (mul_div_cancel₀ v hw0.ne').symm
            _ ≤ (1 + ((k + 1 : ℕ) : ℝ) ^ (-r)) * (binVal (-r) G * ρ) :=
                mul_le_mul_of_nonneg_left h2 hw0.le
            _ = (1 + ((k + 1 : ℕ) : ℝ) ^ (-r)) * binVal (-r) G * ρ := by ring
      · -- `v` is smaller than `1 + (k+1)^(-r)`, which is at most a value of a set beyond `k + 1`
        obtain ⟨G₁, hG₁, hwG⟩ := hK (k + 1) hmem (by omega)
        obtain ⟨G, hG, h1, h2⟩ := ih' v hv ⟨G₁, hG₁, hvw.le.trans hwG⟩
        refine ⟨G, fun q hq => ⟨(hG q hq).1, ?_⟩, h1, h2⟩
        have := (hG q hq).2
        omega
    · -- `k + 1` does not belong to `Λ`
      have hG₀' : ∀ q ∈ G₀, q ∈ Λ ∧ k + 1 < q := by
        intro q hq
        have h1 := (hG₀ q hq).1
        have h2 := (hG₀ q hq).2
        have hne : q ≠ k + 1 := by
          intro h
          rw [h] at h1
          exact hmem h1
        exact ⟨h1, by omega⟩
      obtain ⟨G, hG, h1, h2⟩ := ih' v hv ⟨G₀, hG₀', hvG⟩
      refine ⟨G, fun q hq => ⟨(hG q hq).1, ?_⟩, h1, h2⟩
      have := (hG q hq).2
      omega

/-- **Density.**  Suppose that for every `q ∈ Λ` with `q > P` the number `1 + q^(-r)` is at most
the value of a finite set of elements of `Λ` that are larger than `q`.  Then every `v ≥ 1` that is
at most the value of a finite set of elements `> P` of `Λ` is approximated from below, in the
multiplicative sense, by such values. -/
theorem binVal_dense {Λ : Set ℕ} {r : ℝ} (hr : 1 < r) {P : ℕ}
    (hK : ∀ q ∈ Λ, P < q → ∃ G : Finset ℕ, (∀ q' ∈ G, q' ∈ Λ ∧ q < q') ∧
      1 + (q : ℝ) ^ (-r) ≤ binVal (-r) G)
    {v : ℝ} (hv : 1 ≤ v) {G₀ : Finset ℕ} (hG₀ : ∀ q ∈ G₀, q ∈ Λ ∧ P < q)
    (hvG : v ≤ binVal (-r) G₀) {ρ : ℝ} (hρ : 1 < ρ) :
    ∃ G : Finset ℕ, (∀ q ∈ G, q ∈ Λ ∧ P < q) ∧ binVal (-r) G ≤ v ∧ v ≤ binVal (-r) G * ρ := by
  obtain ⟨M, hM⟩ := binVal_tail_small hr hρ
  have hM' : ∀ G : Finset ℕ, (∀ q ∈ G, max M P < q) → binVal (-r) G ≤ ρ :=
    fun G hG => hM G fun q hq => lt_of_le_of_lt (le_max_left M P) (hG q hq)
  have hle := le_max_right M P
  exact binVal_dense_aux hK hM' (max M P - P) P (by omega) le_rfl v hv ⟨G₀, hG₀, hvG⟩

/-- Under the hypothesis of `binVal_dense`, the closure of the set of the values of the finite
sets of elements `> P` of `Λ` is an interval. -/
theorem isPreconnected_closure_binRange_above {Λ : Set ℕ} {r : ℝ} (hr : 1 < r) {P : ℕ}
    (hK : ∀ q ∈ Λ, P < q → ∃ G : Finset ℕ, (∀ q' ∈ G, q' ∈ Λ ∧ q < q') ∧
      1 + (q : ℝ) ^ (-r) ≤ binVal (-r) G) :
    IsPreconnected (closure (binRange (binAbove Λ P) (-r))) := by
  have hsub : closure (binRange (binAbove Λ P) (-r)) ⊆ Set.Ici 1 := by
    refine closure_minimal ?_ isClosed_Ici
    rintro x ⟨F, -, rfl⟩
    exact one_le_binVal _ F
  refine Set.OrdConnected.isPreconnected ⟨fun x hx y hy z hz => ?_⟩
  rcases eq_or_lt_of_le hz.2 with hzy | hzy
  · rw [hzy]
    exact hy
  · have hz1 : 1 ≤ z := le_trans (hsub hx) hz.1
    -- a value above `z`
    obtain ⟨u, hu, hdist⟩ := Metric.mem_closure_iff.mp hy (y - z) (by linarith)
    obtain ⟨G₀, hG₀, rfl⟩ := hu
    have hzu : z ≤ binVal (-r) G₀ := by
      rw [Real.dist_eq, abs_lt] at hdist
      linarith [hdist.2]
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hz0 : 0 < z + 1 := by linarith
    have hεz : 0 < ε / (z + 1) := div_pos hε hz0
    obtain ⟨G, hG, h1, h2⟩ := binVal_dense hr hK hz1 hG₀ hzu (ρ := 1 + ε / (z + 1)) (by linarith)
    refine ⟨binVal (-r) G, ⟨G, hG, rfl⟩, ?_⟩
    have h3 : binVal (-r) G * (ε / (z + 1)) < ε := by
      calc binVal (-r) G * (ε / (z + 1)) ≤ z * (ε / (z + 1)) :=
            mul_le_mul_of_nonneg_right h1 hεz.le
        _ < (z + 1) * (ε / (z + 1)) := mul_lt_mul_of_pos_right (by linarith) hεz
        _ = ε := mul_div_cancel₀ ε hz0.ne'
    have h4 : binVal (-r) G * (1 + ε / (z + 1)) =
        binVal (-r) G + binVal (-r) G * (ε / (z + 1)) := by ring
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

/-- A union of finitely many preconnected sets has at most as many connected components as there
are sets. -/
theorem numComponents_biUnion_le_card {ι : Type*} (s : Finset ι) (K : ι → Set ℝ)
    (hK : ∀ i ∈ s, IsPreconnected (K i)) : numComponents (⋃ i ∈ s, K i) ≤ s.card := by
  have h : numComponents (⋃ i ∈ s, K i) ≤ (s.toList.length : ℕ) := by
    refine numComponents_le_of_cover (fun j : Fin s.toList.length => K (s.toList.get j)) ?_ ?_ ?_
    · intro j x hx
      exact Set.mem_iUnion₂.mpr ⟨s.toList.get j, Finset.mem_toList.mp (List.get_mem _ j), hx⟩
    · intro x hx
      obtain ⟨i, hi, hx'⟩ := Set.mem_iUnion₂.mp hx
      obtain ⟨j, rfl⟩ := List.get_of_mem (Finset.mem_toList.mpr hi)
      exact ⟨j, hx'⟩
    · intro j
      exact hK _ (Finset.mem_toList.mp (List.get_mem _ j))
  rwa [Finset.length_toList] at h

/-- **The upper bound, general form.**  Suppose that for every `q ∈ Λ` with `q > P` the number
`1 + q^(-r)` is at most the value of a finite set of elements of `Λ` that are larger than `q`.
Then `Nbin Λ (-r) ≤ 2^(binCount Λ P)`. -/
theorem Nbin_le_two_pow_of_forall {Λ : Set ℕ} {r : ℝ} (hr : 1 < r) {P : ℕ}
    (hK : ∀ q ∈ Λ, P < q → ∃ G : Finset ℕ, (∀ q' ∈ G, q' ∈ Λ ∧ q < q') ∧
      1 + (q : ℝ) ^ (-r) ≤ binVal (-r) G) :
    Nbin Λ (-r) ≤ 2 ^ binCount Λ P := by
  have hpre := isPreconnected_closure_binRange_above hr hK
  have hK' : ∀ T ∈ (binLe Λ P).powerset, IsPreconnected
      (closure ((fun x => binVal (-r) T * x) '' binRange (binAbove Λ P) (-r))) := by
    intro T _
    rw [closure_image_mul _ (binVal_pos _ T).ne']
    exact hpre.image _ (continuous_const.mul continuous_id).continuousOn
  have h := numComponents_biUnion_le_card (binLe Λ P).powerset _ hK'
  rw [Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat] at h
  unfold Nbin
  rw [binRange_eq_biUnion Λ P (-r), Finset.closure_biUnion]
  exact h

/-- If `Λ` contains all primes, `P ≥ 3042` and `4^r ≤ 2P`, then the hypothesis of
`Nbin_le_two_pow_of_forall` holds: the primes in `(q, 2q]` can be used. -/
theorem exists_primes_above {Λ : Set ℕ} (hprimes : ∀ p : ℕ, p.Prime → p ∈ Λ) {r : ℝ} (hr : 1 < r)
    {P : ℕ} (hP : 3042 ≤ P) (hPr : (4 : ℝ) ^ r ≤ 2 * P) :
    ∀ q ∈ Λ, P < q → ∃ G : Finset ℕ, (∀ q' ∈ G, q' ∈ Λ ∧ q < q') ∧
      1 + (q : ℝ) ^ (-r) ≤ binVal (-r) G := by
  intro q _ hPq
  refine ⟨(Finset.Ioc q (2 * q)).filter Nat.Prime, fun q' hq' => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq'
    exact ⟨hprimes q' h2, (Finset.mem_Ioc.mp h1).1⟩
  · have hq2 : (4 : ℝ) ^ r ≤ 2 * q := by
      have : (P : ℝ) ≤ q := by exact_mod_cast hPq.le
      linarith
    have h1 := rpow_le_sum_primes_Ioc hr (by omega : 3042 ≤ q) hq2
    have h2 := unitary_one_add_sum_le_prod ((Finset.Ioc q (2 * q)).filter Nat.Prime)
      (fun q' : ℕ => (q' : ℝ) ^ (-r)) (fun i _ => Real.rpow_nonneg (Nat.cast_nonneg i) _)
    unfold binVal
    linarith

/-- **The upper bound.**  Let `Λ` be a set of integers that contains all primes, let `r > 1` and
let `P ≥ 3042` be an integer with `4^r ≤ 2P`.  Then `Nbin Λ (-r) ≤ 2^(binCount Λ P)`. -/
theorem Nbin_le_two_pow {Λ : Set ℕ} (hprimes : ∀ p : ℕ, p.Prime → p ∈ Λ) {r : ℝ} (hr : 1 < r)
    {P : ℕ} (hP : 3042 ≤ P) (hPr : (4 : ℝ) ^ r ≤ 2 * P) : Nbin Λ (-r) ≤ 2 ^ binCount Λ P :=
  Nbin_le_two_pow_of_forall hr (exists_primes_above hprimes hr hP hPr)

/-- **Finiteness.**  If `Λ` contains all primes, then `Nbin Λ (-r)` is finite for every
`r > 1`. -/
theorem Nbin_lt_top {Λ : Set ℕ} (hprimes : ∀ p : ℕ, p.Prime → p ∈ Λ) {r : ℝ} (hr : 1 < r) :
    Nbin Λ (-r) < ⊤ := by
  have h1 : (4 : ℝ) ^ r ≤ ((max 3042 ⌈(4 : ℝ) ^ r⌉₊ : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 3042 ⌈(4 : ℝ) ^ r⌉₊)
  have h2 : (0 : ℝ) ≤ ((max 3042 ⌈(4 : ℝ) ^ r⌉₊ : ℕ) : ℝ) := Nat.cast_nonneg _
  refine lt_of_le_of_lt (Nbin_le_two_pow hprimes hr (P := max 3042 ⌈(4 : ℝ) ^ r⌉₊)
    (le_max_left _ _) (by linarith)) ?_
  rw [← Nat.cast_ofNat, ← Nat.cast_pow]
  exact ENat.natCast_lt_top _

/-- If `Λ` contains all primes, then `Nbin Λ (-r)` is a natural number for every `r > 1`. -/
theorem exists_Nbin_eq {Λ : Set ℕ} (hprimes : ∀ p : ℕ, p.Prime → p ∈ Λ) {r : ℝ} (hr : 1 < r) :
    ∃ m : ℕ, Nbin Λ (-r) = m := by
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (Nbin_lt_top hprimes hr).ne
  exact ⟨m, hm.symm⟩

/-! ### Exponents `t ≥ -1` -/

/-- If `Λ` contains all primes and `-1 ≤ t < 0`, then the closure of `binRange Λ t` is
`[1, ∞)`. -/
theorem Nbin_eq_one {Λ : Set ℕ} (hprimes : ∀ p : ℕ, p.Prime → p ∈ Λ) {t : ℝ} (ht1 : -1 ≤ t)
    (ht0 : t < 0) : Nbin Λ t = 1 := by
  have hcl : closure (binRange Λ t) = Set.Ici 1 := by
    apply Set.Subset.antisymm
    · refine closure_minimal ?_ isClosed_Ici
      rintro x ⟨F, -, rfl⟩
      exact one_le_binVal t F
    · intro v hv
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨n, hn, h1, h2⟩ := zubSmall_dense_squarefree ht1 ht0 hv hε
      refine ⟨unitarySigma t n, ⟨n.primeFactors,
        fun q hq => hprimes q (Nat.prime_of_mem_primeFactors hq),
        sqfSigma_of_squarefree t hn⟩, ?_⟩
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
  unfold Nbin
  rw [hcl]
  have h := (SweepComps.single (isClosed_Ici (a := (1 : ℝ))) isPreconnected_Ici
    nonempty_Ici).numComponents_eq
  simpa using h

/-- If `Λ` contains all primes and `t ≥ 0`, then `binRange Λ t` is closed, discrete and infinite,
so that its closure has infinitely many connected components. -/
theorem Nbin_eq_top {Λ : Set ℕ} (hprimes : ∀ p : ℕ, p.Prime → p ∈ Λ) {t : ℝ} (ht : 0 ≤ t) :
    Nbin Λ t = ⊤ := by
  refine numComponents_closure_eq_top (fun B => ?_) ?_
  · rcases ht.eq_or_lt with h0 | hpos
    · -- `t = 0`: the values are powers of two
      subst h0
      obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt B (one_lt_two (α := ℝ))
      refine ((Set.finite_le_nat N).image fun j : ℕ => (2 : ℝ) ^ j).subset ?_
      rintro x ⟨⟨F, -, rfl⟩, hxB⟩
      have hxB' : binVal 0 F ≤ B := hxB
      have e : binVal 0 F = 2 ^ F.card := by
        unfold binVal
        rw [← Finset.prod_const]
        refine Finset.prod_congr rfl fun q _ => ?_
        rw [Real.rpow_zero]
        norm_num
      rw [e] at hxB' ⊢
      refine ⟨F.card, ?_, rfl⟩
      by_contra hlt
      have h1 : (2 : ℝ) ^ N ≤ 2 ^ F.card :=
        pow_le_pow_right₀ one_le_two (le_of_lt (not_le.mp hlt))
      linarith
    · -- `t > 0`: a set with a value `≤ B` consists of small integers
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        (((tendsto_rpow_atTop hpos).comp
          (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_gt_atTop B)
      refine (((Finset.range N).powerset.finite_toSet).image (binVal t)).subset ?_
      rintro x ⟨⟨F, -, rfl⟩, hxB⟩
      have hxB' : binVal t F ≤ B := hxB
      refine ⟨F, ?_, rfl⟩
      rw [Finset.mem_coe, Finset.mem_powerset]
      intro q hq
      rw [Finset.mem_range]
      by_contra hlt
      have h4 : B < (q : ℝ) ^ t := hN q (not_lt.mp hlt)
      have h5 : binVal t {q} ≤ binVal t F := binVal_mono (Finset.singleton_subset_iff.mpr hq) t
      have h6 : binVal t {q} = 1 + (q : ℝ) ^ t := Finset.prod_singleton _ _
      linarith
  · -- the set is not bounded above
    intro hfinite
    obtain ⟨B, hB⟩ := hfinite.bddAbove
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt B (one_lt_two (α := ℝ))
    obtain ⟨F, hF, hcard⟩ := Nat.infinite_setOfPred_prime.exists_subset_card_eq j
    have hFp : ∀ q ∈ F, q.Prime := fun q hq => hF hq
    have hval : (2 : ℝ) ^ j ≤ binVal t F := by
      unfold binVal
      rw [← hcard, ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ => zero_le_two) fun q hq => ?_
      have h1 : (1 : ℝ) ≤ (q : ℝ) ^ t :=
        Real.one_le_rpow (by exact_mod_cast (hFp q hq).one_lt.le) ht
      linarith
    have hle : binVal t F ≤ B := hB ⟨F, fun q hq => hprimes q (hFp q hq), rfl⟩
    linarith

/-! ### The set of values -/

theorem binCount_mono (Λ : Set ℕ) {Q Q' : ℕ} (h : Q ≤ Q') : binCount Λ Q ≤ binCount Λ Q' := by
  refine Finset.card_le_card fun q hq => ?_
  obtain ⟨h1, h2⟩ := mem_binLe.mp hq
  exact mem_binLe.mpr ⟨h1, h2.trans h⟩

/-- If `Λ` contains all primes, then it has at least `π(Q)` elements up to `Q`. -/
theorem primeCounting_le_binCount {Λ : Set ℕ} (hprimes : ∀ p : ℕ, p.Prime → p ∈ Λ) (Q : ℕ) :
    Nat.primeCounting Q ≤ binCount Λ Q := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  refine Finset.card_le_card fun p hp => ?_
  obtain ⟨h1, h2⟩ := Nat.mem_primesLE.mp hp
  exact mem_binLe.mpr ⟨hprimes p h2, h1⟩

/-- A value `Nbin Λ (-r)` that is not divisible by `2^(binCount Λ Q)` is at most
`2^(binCount Λ (max 3042 (4^(Q+1))))`: it can only occur for `r < Q + 1`. -/
theorem Nbin_le_of_not_dvd {Λ : Set ℕ} (hΛ : ProdInj Λ) (h0 : ∀ q ∈ Λ, 0 < q)
    (hprimes : ∀ p : ℕ, p.Prime → p ∈ Λ) {Q m : ℕ} {r : ℝ} (hr : 1 < r) (hm : Nbin Λ (-r) = m)
    (hnd : ¬ 2 ^ binCount Λ Q ∣ m) : m ≤ 2 ^ binCount Λ (max 3042 (4 ^ (Q + 1))) := by
  have hlt : r < (Q : ℝ) + 1 := by
    by_contra h
    exact hnd (two_pow_binCount_dvd hΛ h0 hr (not_lt.mp h) hm)
  have h4 : (4 : ℝ) ^ r ≤ ((4 ^ (Q + 1) : ℕ) : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hlt.le
    have e : (4 : ℝ) ^ ((Q : ℝ) + 1) = ((4 ^ (Q + 1) : ℕ) : ℝ) := by
      rw [← Nat.cast_add_one, Real.rpow_natCast]
      push_cast
      rfl
    rwa [e] at h
  have h5 : ((4 ^ (Q + 1) : ℕ) : ℝ) ≤ ((max 3042 (4 ^ (Q + 1)) : ℕ) : ℝ) := by
    exact_mod_cast le_max_right 3042 (4 ^ (Q + 1))
  have h6 : (0 : ℝ) ≤ ((max 3042 (4 ^ (Q + 1)) : ℕ) : ℝ) := Nat.cast_nonneg _
  have h := Nbin_le_two_pow hprimes hr (P := max 3042 (4 ^ (Q + 1))) (le_max_left _ _)
    (by linarith)
  rw [hm] at h
  exact_mod_cast h

/-- **Values that are not divisible by a given power of two.**  Let `Λ` be a set of positive
integers that contains all primes and whose finite subsets have pairwise different products.  A
natural number of the form `Nbin Λ t`, with `t` real, that is not divisible by
`2^(binCount Λ Q)` is at most `2^(binCount Λ (max 3042 (4^(Q+1))))`. -/
theorem Nbin_value_le_of_not_dvd {Λ : Set ℕ} (hΛ : ProdInj Λ) (h0 : ∀ q ∈ Λ, 0 < q)
    (hprimes : ∀ p : ℕ, p.Prime → p ∈ Λ) {Q m : ℕ} {t : ℝ} (hm : Nbin Λ t = m)
    (hnd : ¬ 2 ^ binCount Λ Q ∣ m) : m ≤ 2 ^ binCount Λ (max 3042 (4 ^ (Q + 1))) := by
  rcases lt_or_ge t (-1) with h1 | h1
  · have hr : 1 < -t := by linarith
    have hm' : Nbin Λ (-(-t)) = m := by rwa [neg_neg]
    exact Nbin_le_of_not_dvd hΛ h0 hprimes hr hm' hnd
  · rcases lt_or_ge t 0 with h0' | h0'
    · rw [Nbin_eq_one hprimes h1 h0'] at hm
      have hm1 : m = 1 := by exact_mod_cast hm.symm
      rw [hm1]
      exact Nat.one_le_two_pow
    · rw [Nbin_eq_top hprimes h0'] at hm
      exact absurd hm (ENat.top_ne_natCast m)

/-- For every `k`, only finitely many natural numbers that are not divisible by `2^k` are of the
form `Nbin Λ t` with `t` real. -/
theorem finite_Nbin_values_not_dvd {Λ : Set ℕ} (hΛ : ProdInj Λ) (h0 : ∀ q ∈ Λ, 0 < q)
    (hprimes : ∀ p : ℕ, p.Prime → p ∈ Λ) (k : ℕ) :
    {m : ℕ | ¬ 2 ^ k ∣ m ∧ ∃ t : ℝ, Nbin Λ t = m}.Finite := by
  obtain ⟨Q, hQ⟩ := (Filter.tendsto_atTop.mp Nat.tendsto_primeCounting k).exists
  refine (Set.finite_le_nat (2 ^ binCount Λ (max 3042 (4 ^ (Q + 1))))).subset ?_
  rintro m ⟨hnd, t, hm⟩
  exact Nbin_value_le_of_not_dvd hΛ h0 hprimes hm fun h =>
    hnd ((pow_dvd_pow 2 (hQ.trans (primeCounting_le_binCount hprimes Q))).trans h)

/-- **Infinitely many integers are not values.**  For every `M` there is an odd integer `m ≥ M`
such that `Nbin Λ t ≠ m` for all real `t`. -/
theorem exists_odd_not_Nbin_value {Λ : Set ℕ} (hΛ : ProdInj Λ) (h0 : ∀ q ∈ Λ, 0 < q)
    (hprimes : ∀ p : ℕ, p.Prime → p ∈ Λ) (M : ℕ) :
    ∃ m : ℕ, M ≤ m ∧ Odd m ∧ ∀ t : ℝ, Nbin Λ t ≠ m := by
  obtain ⟨B, hB⟩ := (finite_Nbin_values_not_dvd hΛ h0 hprimes 1).bddAbove
  refine ⟨2 * (M + B) + 1, by omega, ⟨M + B, rfl⟩, fun t ht => ?_⟩
  have h : 2 * (M + B) + 1 ≤ B := hB ⟨by rw [pow_one]; omega, t, ht⟩
  omega

open Classical in
/-- **The set of values has natural density zero.**  The proportion of the natural numbers
`m < x` that are of the form `Nbin Λ t` with `t` real tends to `0` as `x → ∞`. -/
theorem Nbin_values_density_zero {Λ : Set ℕ} (hΛ : ProdInj Λ) (h0 : ∀ q ∈ Λ, 0 < q)
    (hprimes : ∀ p : ℕ, p.Prime → p ∈ Λ) :
    Filter.Tendsto (fun x : ℕ => (((Finset.range x).filter
      (fun m : ℕ => ∃ t : ℝ, Nbin Λ t = (m : ℕ∞))).card : ℝ) / x) Filter.atTop (nhds 0) :=
  density_zero_of_finite_not_dvd {m : ℕ | ∃ t : ℝ, Nbin Λ t = (m : ℕ∞)}
    (finite_Nbin_values_not_dvd hΛ h0 hprimes)

/-! ### The set of all primes: squarefree arguments -/

/-- For the set of all primes, `binRange` is the set of the values of `σ*_t` at the squarefree
integers. -/
theorem binRange_primes (t : ℝ) :
    binRange {p : ℕ | p.Prime} t = unitarySigma t '' {n : ℕ | Squarefree n} := by
  ext x
  constructor
  · rintro ⟨F, hF, rfl⟩
    exact ⟨∏ q ∈ F, q, squarefree_prod_primes F hF, usig_prod_primes' t F hF⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨n.primeFactors, fun q hq => Nat.prime_of_mem_primeFactors hq,
      sqfSigma_of_squarefree t hn⟩

/-- For the set of all primes, `Nbin` is `Nsqf`. -/
theorem Nbin_primes (t : ℝ) : Nbin {p : ℕ | p.Prime} t = Nsqf t := by
  unfold Nbin Nsqf
  rw [binRange_primes]

/-- For the set of all primes, the finite sets of elements larger than `Q` give the values of
`σ*_t` at the squarefree integers all of whose prime factors exceed `Q`. -/
theorem binRange_primes_above (Q : ℕ) (t : ℝ) :
    binRange (binAbove {p : ℕ | p.Prime} Q) t = unitarySigma t '' sqfCore Q := by
  ext x
  constructor
  · rintro ⟨F, hF, rfl⟩
    have hFp : ∀ q ∈ F, q.Prime := fun q hq => (hF q hq).1
    refine ⟨∏ q ∈ F, q, ⟨squarefree_prod_primes F hFp, fun p hp hdvd => ?_⟩,
      usig_prod_primes' t F hFp⟩
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hdvd
    rw [(Nat.prime_dvd_prime_iff_eq hp (hFp q hq)).1 hpq]
    exact (hF q hq).2
  · rintro ⟨n, ⟨hn, hrough⟩, rfl⟩
    exact ⟨n.primeFactors, fun q hq => ⟨Nat.prime_of_mem_primeFactors hq,
      hrough q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)⟩,
      sqfSigma_of_squarefree t hn⟩

/-- For the set of all primes, `Nbin` of the set of the elements larger than `Q` is `NsqfCore`. -/
theorem Nbin_primes_above (Q : ℕ) (t : ℝ) :
    Nbin (binAbove {p : ℕ | p.Prime} Q) t = NsqfCore Q t := by
  unfold Nbin NsqfCore
  rw [binRange_primes_above]

/-- For the set of all primes, `binCount` is the prime counting function. -/
theorem binCount_primes (Q : ℕ) : binCount {p : ℕ | p.Prime} Q = Nat.primeCounting Q := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  unfold binCount
  congr 1
  ext p
  rw [mem_binLe, Nat.mem_primesLE]
  exact and_comm

end DivRanges
