/-
General lemmas on the number of connected components of a set of real numbers, used for the
results on large exponents:

* a set has at least `n` components if and only if it contains `n` points any two of which are
  separated by a point outside the set (`SepIn.card_le`, `exists_sepIn_of_le`);
* the number of components does not change under multiplication by a positive constant
  (`numComponents_image_mul`);
* the number of components of a finite union of sets which are pairwise separated by a positive
  distance, each lying entirely on one side of each other one, is the sum of the numbers of
  components (`numComponents_biUnion_eq_sum`).
-/
import UnitaryRanges.ZubBasic

namespace DivRanges

open Set

/-! ### Finite sets of pairwise separated points -/

/-- `s` is a finite set of points of `K`, any two of which are separated by a real number that
does not belong to `K`. -/
def SepIn (K : Set ℝ) (s : Finset ℝ) : Prop :=
  (∀ x ∈ s, x ∈ K) ∧ ∀ x ∈ s, ∀ y ∈ s, x < y → ∃ g : ℝ, g ∉ K ∧ x < g ∧ g < y

/-- A set containing `n` pairwise separated points has at least `n` connected components. -/
theorem SepIn.card_le {K : Set ℝ} {s : Finset ℝ} (h : SepIn K s) :
    (s.card : ℕ∞) ≤ numComponents K :=
  le_numComponents_of_separated (fun i => s.orderEmbOfFin rfl i)
    (fun i => h.1 _ (s.orderEmbOfFin_mem rfl i))
    (fun i j hij => h.2 _ (s.orderEmbOfFin_mem rfl i) _ (s.orderEmbOfFin_mem rfl j)
      ((s.orderEmbOfFin rfl).strictMono hij))

/-- A set with at least `n` connected components contains `n` pairwise separated points. -/
theorem exists_sepIn_of_le {K : Set ℝ} {n : ℕ} (h : (n : ℕ∞) ≤ numComponents K) :
    ∃ s : Finset ℝ, s.card = n ∧ SepIn K s := by
  classical
  unfold numComponents at h
  rw [← Cardinal.toENat_mk, Cardinal.natCast_le_toENat, ← Cardinal.mk_fin n,
    Cardinal.le_def] at h
  obtain ⟨e⟩ := h
  -- a representative of each component
  have hrep : ∀ c : ConnectedComponents ↥K, ∃ x : ↥K, ConnectedComponents.mk x = c :=
    fun c => ConnectedComponents.surjective_coe c
  choose rep hrep using hrep
  have hinj : Function.Injective (fun i : Fin n => ((rep (e i) : ↥K) : ℝ)) := by
    intro i j hij
    apply e.injective
    rw [← hrep (e i), ← hrep (e j)]
    exact congrArg _ (Subtype.ext hij)
  refine ⟨Finset.univ.image (fun i : Fin n => ((rep (e i) : ↥K) : ℝ)), ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · intro y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
    exact (rep (e i)).2
  · intro y hy z hz hyz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hz
    by_contra hcon
    -- otherwise the whole interval between the two points lies in `K`
    have hsub : Icc ((rep (e i) : ↥K) : ℝ) ((rep (e j) : ↥K) : ℝ) ⊆ K := by
      intro g hg
      by_contra hgK
      rcases eq_or_lt_of_le hg.1 with h1 | h1
      · exact hgK (h1 ▸ (rep (e i)).2)
      rcases eq_or_lt_of_le hg.2 with h2 | h2
      · exact hgK (h2 ▸ (rep (e j)).2)
      exact hcon ⟨g, hgK, h1, h2⟩
    have hmk := connectedComponents_mk_eq_of_isPreconnected hsub isPreconnected_Icc
      (left_mem_Icc.mpr hyz.le) (right_mem_Icc.mpr hyz.le)
    have hij : e i = e j := by
      rw [← hrep (e i), ← hrep (e j)]
      exact hmk
    have hij' : i = j := e.injective hij
    rw [hij'] at hyz
    exact lt_irrefl _ hyz

/-! ### Multiplication by a positive constant -/

theorem SepIn.image_mul {K : Set ℝ} {s : Finset ℝ} (h : SepIn K s) {c : ℝ} (hc : 0 < c) :
    SepIn ((fun x => c * x) '' K) (s.image (fun x => c * x)) := by
  refine ⟨?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨x, h.1 x hx, rfl⟩
  · intro y hy z hz hyz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hz
    have hxx : x < x' := lt_of_mul_lt_mul_left hyz hc.le
    obtain ⟨g, hg, h1, h2⟩ := h.2 x hx x' hx' hxx
    refine ⟨c * g, ?_, mul_lt_mul_of_pos_left h1 hc, mul_lt_mul_of_pos_left h2 hc⟩
    rintro ⟨g', hg', hgg⟩
    have hgg' : g' = g := mul_left_cancel₀ hc.ne' hgg
    exact hg (hgg' ▸ hg')

/-- Multiplication by a positive constant does not change the number of components. -/
theorem numComponents_image_mul (K : Set ℝ) {c : ℝ} (hc : 0 < c) :
    numComponents ((fun x => c * x) '' K) = numComponents K := by
  have key : ∀ (K : Set ℝ) (c : ℝ), 0 < c →
      numComponents K ≤ numComponents ((fun x => c * x) '' K) := by
    intro K c hc
    refine ENat.forall_natCast_le_iff_le.mp fun n hn => ?_
    obtain ⟨s, hs, hsep⟩ := exists_sepIn_of_le hn
    have h1 := (hsep.image_mul hc).card_le
    rwa [Finset.card_image_of_injective _ (mul_right_injective₀ hc.ne'), hs] at h1
  refine le_antisymm ?_ (key K c hc)
  have h2 := key ((fun x => c * x) '' K) c⁻¹ (inv_pos.mpr hc)
  have h3 : (fun x => c⁻¹ * x) '' ((fun x => c * x) '' K) = K := by
    rw [Set.image_image]
    have : (fun x : ℝ => c⁻¹ * (c * x)) = id := by
      funext x
      rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
      rfl
    rw [this, Set.image_id]
  rwa [h3] at h2

/-! ### Unions of separated sets -/

/-- Separation by a positive distance passes to closures. -/
theorem closure_add_le {A B : Set ℝ} {δ : ℝ} (h : ∀ x ∈ A, ∀ y ∈ B, x + δ ≤ y) :
    ∀ x ∈ closure A, ∀ y ∈ closure B, x + δ ≤ y := by
  intro x hx y hy
  have h1 : ∀ y ∈ B, x + δ ≤ y := by
    intro y hy
    have hsub : closure A ⊆ {x : ℝ | x + δ ≤ y} :=
      closure_minimal (fun a ha => h a ha y hy)
        (isClosed_le (continuous_id.add continuous_const) continuous_const)
    exact hsub hx
  have hsub : closure B ⊆ {y : ℝ | x + δ ≤ y} :=
    closure_minimal h1 (isClosed_le continuous_const continuous_id)
  exact hsub hy

/-- **Additivity.**  Let `K i` (`i ∈ I`) be finitely many sets of real numbers such that, for
`i ≠ j`, either every element of `K i` is smaller by at least `δ > 0` than every element of `K j`,
or the other way round.  Then the number of connected components of the union is the sum of the
numbers of connected components of the sets `K i`. -/
theorem numComponents_biUnion_eq_sum {ι : Type*} (I : Finset ι) (K : ι → Set ℝ) {δ : ℝ}
    (hδ : 0 < δ)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      (∀ x ∈ K i, ∀ y ∈ K j, x + δ ≤ y) ∨ (∀ x ∈ K i, ∀ y ∈ K j, y + δ ≤ x)) :
    numComponents (⋃ i ∈ I, K i) = ∑ i ∈ I, numComponents (K i) := by
  classical
  -- a point between two points of one piece, outside this piece, is outside all pieces
  have hnotmem : ∀ i ∈ I, ∀ x ∈ K i, ∀ y ∈ K i, ∀ g : ℝ, x < g → g < y → g ∉ K i →
      g ∉ ⋃ j ∈ I, K j := by
    intro i hi x hx y hy g hxg hgy hgi hg
    obtain ⟨j, hj, hgj⟩ := mem_iUnion₂.mp hg
    by_cases hij : i = j
    · exact hgi (hij ▸ hgj)
    · rcases hsep i hi j hj hij with h | h
      · have := h y hy g hgj
        linarith
      · have := h x hx g hgj
        linarith
  apply le_antisymm
  · -- `≤`: separated points of the union are separated in the pieces
    refine ENat.forall_natCast_le_iff_le.mp fun n hn => ?_
    obtain ⟨s, hs, hs1, hs2⟩ := exists_sepIn_of_le hn
    have hpiece : ∀ i ∈ I,
        ((s.filter (fun x => x ∈ K i)).card : ℕ∞) ≤ numComponents (K i) := by
      intro i hi
      refine SepIn.card_le ⟨fun x hx => (Finset.mem_filter.mp hx).2, ?_⟩
      intro x hx y hy hxy
      obtain ⟨g, hg, h1, h2⟩ :=
        hs2 x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy
      exact ⟨g, fun hgi => hg (mem_iUnion₂.mpr ⟨i, hi, hgi⟩), h1, h2⟩
    have hsub : s ⊆ I.biUnion (fun i => s.filter (fun x => x ∈ K i)) := by
      intro x hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hs1 x hx)
      exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hx, hxi⟩⟩
    have hle : s.card ≤ ∑ i ∈ I, (s.filter (fun x => x ∈ K i)).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    calc (n : ℕ∞) = (s.card : ℕ∞) := by rw [hs]
      _ ≤ ((∑ i ∈ I, (s.filter (fun x => x ∈ K i)).card : ℕ) : ℕ∞) := by exact_mod_cast hle
      _ = ∑ i ∈ I, ((s.filter (fun x => x ∈ K i)).card : ℕ∞) := by push_cast; rfl
      _ ≤ ∑ i ∈ I, numComponents (K i) := Finset.sum_le_sum hpiece
  · -- `≥`
    by_cases htop : ∃ i ∈ I, numComponents (K i) = ⊤
    · obtain ⟨i, hi, hitop⟩ := htop
      have hU : numComponents (⋃ j ∈ I, K j) = ⊤ := by
        refine ENat.eq_top_iff_forall_ge.mpr fun n => ?_
        obtain ⟨s, hs, hs1, hs2⟩ :=
          exists_sepIn_of_le (K := K i) (n := n) (by rw [hitop]; exact le_top)
        rw [← hs]
        refine SepIn.card_le ⟨fun x hx => mem_iUnion₂.mpr ⟨i, hi, hs1 x hx⟩, ?_⟩
        intro x hx y hy hxy
        obtain ⟨g, hg, h1, h2⟩ := hs2 x hx y hy hxy
        exact ⟨g, hnotmem i hi x (hs1 x hx) y (hs1 y hy) g h1 h2 hg, h1, h2⟩
      rw [hU]
      exact le_top
    · have hfin : ∀ i ∈ I, ∃ s : Finset ℝ,
          (s.card : ℕ∞) = numComponents (K i) ∧ SepIn (K i) s := by
        intro i hi
        obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (fun h => htop ⟨i, hi, h⟩)
        obtain ⟨s, hs, hsep'⟩ := exists_sepIn_of_le (K := K i) (n := n) (by rw [hn])
        exact ⟨s, by rw [hs, hn], hsep'⟩
      choose! S hS1 hS2 using hfin
      have hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (S i) (S j) := by
        intro i hi j hj hij
        rw [Finset.disjoint_left]
        intro x hxi hxj
        rcases hsep i hi j hj hij with h | h
        · have := h x ((hS2 i hi).1 x hxi) x ((hS2 j hj).1 x hxj)
          linarith
        · have := h x ((hS2 i hi).1 x hxi) x ((hS2 j hj).1 x hxj)
          linarith
      have hcard : ((I.biUnion S).card : ℕ∞) = ∑ i ∈ I, numComponents (K i) := by
        rw [Finset.card_biUnion (fun i hi j hj hij => hdisj i hi j hj hij)]
        push_cast
        exact Finset.sum_congr rfl fun i hi => hS1 i hi
      rw [← hcard]
      refine SepIn.card_le ⟨?_, ?_⟩
      · intro x hx
        obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
        exact mem_iUnion₂.mpr ⟨i, hi, (hS2 i hi).1 x hxi⟩
      · intro x hx y hy hxy
        obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
        obtain ⟨j, hj, hyj⟩ := Finset.mem_biUnion.mp hy
        have hxK := (hS2 i hi).1 x hxi
        have hyK := (hS2 j hj).1 y hyj
        by_cases hij : i = j
        · subst hij
          obtain ⟨g, hg, h1, h2⟩ := (hS2 i hi).2 x hxi y hyj hxy
          exact ⟨g, hnotmem i hi x hxK y hyK g h1 h2 hg, h1, h2⟩
        · -- different pieces: `K i` lies below `K j`
          have hlow : ∀ a ∈ K i, ∀ b ∈ K j, a + δ ≤ b := by
            rcases hsep i hi j hj hij with h | h
            · exact h
            · have := h x hxK y hyK
              linarith
          have hbdd : BddAbove (K i) :=
            ⟨y - δ, fun a ha => by have := hlow a ha y hyK; linarith⟩
          have hne : (K i).Nonempty := ⟨x, hxK⟩
          have hxz : x ≤ sSup (K i) := le_csSup hbdd hxK
          have hzy : sSup (K i) ≤ y - δ :=
            csSup_le hne fun a ha => by have := hlow a ha y hyK; linarith
          refine ⟨sSup (K i) + δ / 2, ?_, by linarith, by linarith⟩
          intro hg
          obtain ⟨l, hl, hgl⟩ := mem_iUnion₂.mp hg
          by_cases hil : i = l
          · subst hil
            have := le_csSup hbdd hgl
            linarith
          · rcases hsep i hi l hl hil with h | h
            · have : sSup (K i) ≤ sSup (K i) + δ / 2 - δ :=
                csSup_le hne fun a ha => by have := h a ha _ hgl; linarith
              linarith
            · have := h x hxK _ hgl
              linarith

/-- The decomposition of the closure of the image of a set of integers according to a
classification `κ` with finitely many classes which are separated as in
`numComponents_biUnion_eq_sum`. -/
theorem numComponents_closure_image_eq_sum {α : Type*} (F : ℕ → ℝ) (κ : ℕ → α)
    (I : Finset α) (C : Set ℕ) (hκ : ∀ n ∈ C, κ n ∈ I) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ a ∈ I, ∀ b ∈ I, a ≠ b →
      (∀ n ∈ C, ∀ n' ∈ C, κ n = a → κ n' = b → F n + δ ≤ F n') ∨
      (∀ n ∈ C, ∀ n' ∈ C, κ n = a → κ n' = b → F n' + δ ≤ F n)) :
    numComponents (closure (F '' C)) =
      ∑ a ∈ I, numComponents (closure (F '' {n | n ∈ C ∧ κ n = a})) := by
  have hunion : F '' C = ⋃ a ∈ I, F '' {n | n ∈ C ∧ κ n = a} := by
    ext v
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact mem_iUnion₂.mpr ⟨κ n, hκ n hn, n, ⟨hn, rfl⟩, rfl⟩
    · intro hv
      obtain ⟨a, -, n, ⟨hn, -⟩, rfl⟩ := mem_iUnion₂.mp hv
      exact ⟨n, hn, rfl⟩
  rw [hunion, Finset.closure_biUnion]
  refine numComponents_biUnion_eq_sum I _ hδ fun a ha b hb hab => ?_
  rcases hsep a ha b hb hab with h | h
  · left
    apply closure_add_le
    rintro _ ⟨n, ⟨hn, hna⟩, rfl⟩ _ ⟨n', ⟨hn', hnb⟩, rfl⟩
    exact h n hn n' hn' hna hnb
  · right
    intro x hx y hy
    refine closure_add_le ?_ y hy x hx
    rintro _ ⟨n', ⟨hn', hnb⟩, rfl⟩ _ ⟨n, ⟨hn, hna⟩, rfl⟩
    exact h n hn n' hn' hna hnb

end DivRanges
