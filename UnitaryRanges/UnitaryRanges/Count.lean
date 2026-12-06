/-
Counting connected components of a finite union of closed intervals by the certified sweep.
-/
import UnitaryRanges.Defs

namespace DivRanges

open Set

/-! ### The fuel-based merge sort returns a permutation -/

/-- The fuel-based merge returns a permutation of the concatenation of its inputs. -/
theorem mergeF_perm {α : Type} (le : α → α → Bool) :
    ∀ (n : ℕ) (l₁ l₂ : List α), (mergeF le n l₁ l₂).Perm (l₁ ++ l₂)
  | 0, l₁, l₂ => by simp [mergeF]
  | _ + 1, [], l₂ => by simp [mergeF]
  | _ + 1, a :: l₁, [] => by simp [mergeF]
  | n + 1, a :: l₁, b :: l₂ => by
    rw [mergeF]
    split_ifs
    · exact (mergeF_perm le n l₁ (b :: l₂)).cons a
    · exact ((mergeF_perm le n (a :: l₁) l₂).cons b).trans List.perm_middle.symm

/-- The fuel-based merge sort returns a permutation of its input (for any fuel). -/
theorem msortF_perm {α : Type} (le : α → α → Bool) :
    ∀ (n : ℕ) (l : List α), (msortF le n l).Perm l
  | 0, l => by simp [msortF]
  | n + 1, l => by
    rw [msortF]
    split_ifs
    · exact List.Perm.refl _
    · refine (mergeF_perm le _ _ _).trans ?_
      have h := (msortF_perm le n (l.take (l.length / 2))).append
        (msortF_perm le n (l.drop (l.length / 2)))
      rwa [List.take_append_drop] at h

/-- The fuel-based merge sort returns a permutation of its input. -/
theorem msortB_perm (l : List Bnd) : (msortB l).Perm l :=
  msortF_perm _ _ _

/-! ### Counting connected components of a finite disjoint union of closed connected sets -/

/-- If `V i` is a finite family of pairwise disjoint, closed, preconnected, nonempty subsets of a
topological space, then the union of the `V i` (with the subspace topology) has exactly as many
connected components as there are indices. -/
theorem count_card_connectedComponents_iUnion {X ι : Type*} [TopologicalSpace X] [Finite ι]
    (V : ι → Set X) (hd : Pairwise (Function.onFun Disjoint V)) (hc : ∀ i, IsClosed (V i))
    (hp : ∀ i, IsPreconnected (V i)) (hn : ∀ i, (V i).Nonempty) :
    ENat.card (ConnectedComponents ↥(⋃ i, V i)) = ENat.card ι := by
  have hsub : ∀ i, V i ⊆ ⋃ i, V i := fun i => Set.subset_iUnion V i
  let U : ι → Set ↥(⋃ i, V i) := fun i => Subtype.val ⁻¹' V i
  have hclopen : ∀ i, IsClopen (U i) := by
    intro i
    refine ⟨(hc i).preimage continuous_subtypeVal, ?_⟩
    rw [← isClosed_compl_iff]
    have hcompl : (U i)ᶜ = Subtype.val ⁻¹' (⋃ j ∈ {j | j ≠ i}, V j) := by
      ext ⟨x, hx⟩
      simp only [U, mem_compl_iff, mem_preimage, mem_iUnion, mem_ofPred_eq, exists_prop]
      constructor
      · intro hxi
        obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hx
        exact ⟨j, fun h => hxi (h ▸ hj), hj⟩
      · rintro ⟨j, hji, hj⟩ hxi
        exact Set.disjoint_left.1 (hd hji) hj hxi
    rw [hcompl]
    exact ((Set.toFinite _).isClosed_biUnion fun j _ => hc j).preimage continuous_subtypeVal
  have hdisj : Pairwise (Function.onFun Disjoint U) := fun i j hij =>
    (hd hij).preimage _
  have hunion : ⋃ i, U i = Set.univ := by
    ext ⟨x, hx⟩
    simpa [U] using hx
  have hconn : ∀ i, IsConnected (U i) := by
    intro i
    constructor
    · obtain ⟨x, hx⟩ := hn i
      exact ⟨⟨x, hsub i hx⟩, hx⟩
    · rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
      have himg : Subtype.val '' U i = V i := by
        rw [Subtype.image_preimage_coe]
        exact inter_eq_right.2 (hsub i)
      rw [himg]
      exact hp i
  exact ENat.card_congr
    (ConnectedComponents.equivOfIsClopenOfIsConnected hclopen hdisj hunion hconn)

/-- The union of a list of pairwise disjoint, closed, preconnected, nonempty sets of real numbers
has exactly as many connected components as the list has entries. -/
theorem numComponents_biUnion_list (Vs : List (Set ℝ)) (hd : Vs.Pairwise Disjoint)
    (hV : ∀ V ∈ Vs, IsClosed V ∧ IsPreconnected V ∧ V.Nonempty) :
    numComponents (⋃ V ∈ Vs, V) = Vs.length := by
  have hU : (⋃ V ∈ Vs, V) = ⋃ i : Fin Vs.length, Vs.get i := by
    ext x
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨V, hV, hx⟩
      obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hV
      exact ⟨i, hx⟩
    · rintro ⟨i, hx⟩
      exact ⟨_, List.get_mem _ _, hx⟩
  rw [hU]
  unfold numComponents
  rw [count_card_connectedComponents_iUnion (fun i : Fin Vs.length => Vs.get i)]
  · simp
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact List.pairwise_iff_get.1 hd i j h
    · exact (List.pairwise_iff_get.1 hd j i h).symm
  · exact fun i => (hV _ (List.get_mem _ _)).1
  · exact fun i => (hV _ (List.get_mem _ _)).2.1
  · exact fun i => (hV _ (List.get_mem _ _)).2.2

/-- `K` is the union of `n` pairwise disjoint, closed, preconnected, nonempty sets. -/
def SweepComps (K : Set ℝ) (n : ℕ) : Prop :=
  ∃ Vs : List (Set ℝ), Vs.length = n ∧ K = ⋃ V ∈ Vs, V ∧ Vs.Pairwise Disjoint ∧
    ∀ V ∈ Vs, IsClosed V ∧ IsPreconnected V ∧ V.Nonempty

/-- A disjoint union of `n` closed, preconnected, nonempty sets has `n` connected components. -/
theorem SweepComps.numComponents_eq {K : Set ℝ} {n : ℕ} (h : SweepComps K n) :
    numComponents K = n := by
  obtain ⟨Vs, rfl, rfl, hd, hV⟩ := h
  exact numComponents_biUnion_list Vs hd hV

/-- The empty set is the union of zero sets. -/
theorem sweepComps_empty : SweepComps ∅ 0 :=
  ⟨[], rfl, by simp, List.Pairwise.nil, by simp⟩

/-- A single closed, preconnected, nonempty set. -/
theorem SweepComps.single {V : Set ℝ} (hc : IsClosed V) (hp : IsPreconnected V)
    (hn : V.Nonempty) : SweepComps V 1 :=
  ⟨[V], rfl, by simp, List.pairwise_singleton _ _, by simp [hc, hp, hn]⟩

/-- Adding one more closed, preconnected, nonempty set which is disjoint from the others. -/
theorem SweepComps.cons {K V : Set ℝ} {n : ℕ} (h : SweepComps K n) (hc : IsClosed V)
    (hp : IsPreconnected V) (hn : V.Nonempty) (hd : Disjoint V K) :
    SweepComps (V ∪ K) (n + 1) := by
  obtain ⟨Vs, rfl, rfl, hdis, hV⟩ := h
  refine ⟨V :: Vs, rfl, by simp, List.pairwise_cons.2 ⟨fun W hW => ?_, hdis⟩, ?_⟩
  · exact hd.mono_right (Set.subset_iUnion₂ (s := fun W (_ : W ∈ Vs) => W) W hW)
  · intro W hW
    rcases List.mem_cons.1 hW with rfl | hW
    · exact ⟨hc, hp, hn⟩
    · exact hV W hW

/-! ### Soundness of the sweep -/

/-- Splitting off the first interval of a union of intervals indexed by a list. -/
theorem sweep_biUnion_cons_Icc (xy : ℝ × ℝ) (R : List (ℝ × ℝ)) :
    (⋃ z ∈ xy :: R, Icc z.1 z.2) = Icc xy.1 xy.2 ∪ ⋃ z ∈ R, Icc z.1 z.2 := by
  ext x
  simp

/-- The invariant of the sweep.  `V₀` is the current chain: a closed connected set contained in
`(sep / sc, ryh / sc]` which contains two points `a ≤ b` with `sc * a ≤ fx` and `ry ≤ sc * b`.
If the sweep of the remaining bounds `B` returns `k`, then the union of `V₀` and the remaining
intervals is a disjoint union of `k + 1` closed connected sets, all contained in
`(sep / sc, ∞)`. -/
theorem sweepAux_sound {sc : ℝ} (hsc : 0 < sc) {R : List (ℝ × ℝ)} {B : List Bnd}
    (hRB : List.Forall₂ (IsBnd sc) R B) :
    ∀ (sep fx ry ryh : ℕ) (V₀ : Set ℝ) (k : ℕ), IsClosed V₀ → IsPreconnected V₀ →
      V₀ ⊆ Ioc ((sep : ℝ) / sc) ((ryh : ℝ) / sc) →
      (∃ a ∈ V₀, ∃ b ∈ V₀, a ≤ b ∧ sc * a ≤ fx ∧ (ry : ℝ) ≤ sc * b) →
      sweepAux sep fx ry ryh B = some k →
      SweepComps (V₀ ∪ ⋃ xy ∈ R, Icc xy.1 xy.2) (k + 1) ∧
        (V₀ ∪ ⋃ xy ∈ R, Icc xy.1 xy.2) ⊆ Ioi ((sep : ℝ) / sc) := by
  induction hRB with
  | nil =>
    rintro sep fx ry ryh V₀ k hc hp hsub ⟨a, ha, b, hb, hab, hfx, hry⟩ hk
    simp only [sweepAux, Option.some.injEq] at hk
    subst hk
    simp only [List.not_mem_nil, iUnion_of_empty, iUnion_empty, union_empty]
    exact ⟨SweepComps.single hc hp ⟨a, ha⟩, fun x hx => (hsub hx).1⟩
  | @cons xy it R B hxy hRB ih =>
    rintro sep fx ry ryh V₀ k hc hp hsub ⟨a, ha, b, hb, hab, hfx, hry⟩ hk
    obtain ⟨hxy1, hxl, hxh, hyl, hyh⟩ := hxy
    rw [sweep_biUnion_cons_Icc]
    rw [sweepAux] at hk
    split_ifs at hk with h1 h2
    · -- the interval is linked to the current chain
      obtain ⟨h1a, h1b, h1c⟩ := h1
      have hsepx : (sep : ℝ) / sc < xy.1 := by
        rw [div_lt_iff₀ hsc]
        have : (sep : ℝ) < it.xl := by exact_mod_cast h1a
        linarith
      have hxb : xy.1 ≤ b := by
        have h1 : (it.xh : ℝ) ≤ ry := by exact_mod_cast h1b
        have h2 : sc * xy.1 ≤ sc * b := by linarith
        exact le_of_mul_le_mul_left h2 hsc
      have hay : a ≤ xy.2 := by
        have h1 : (fx : ℝ) ≤ it.yl := by exact_mod_cast h1c
        have h2 : sc * a ≤ sc * xy.2 := by linarith
        exact le_of_mul_le_mul_left h2 hsc
      have hIcc : Icc a b ⊆ V₀ := hp.Icc_subset ha hb
      have hm1 : max xy.1 a ∈ V₀ := hIcc ⟨le_max_right _ _, max_le hxb hab⟩
      have hm2 : max xy.1 a ∈ Icc xy.1 xy.2 := ⟨le_max_left _ _, max_le hxy1 hay⟩
      have hp' : IsPreconnected (V₀ ∪ Icc xy.1 xy.2) :=
        IsPreconnected.union _ hm1 hm2 hp isPreconnected_Icc
      have hc' : IsClosed (V₀ ∪ Icc xy.1 xy.2) := hc.union isClosed_Icc
      have hsub' : V₀ ∪ Icc xy.1 xy.2 ⊆
          Ioc ((sep : ℝ) / sc) (((max ryh it.yh : ℕ) : ℝ) / sc) := by
        rw [Nat.cast_max]
        apply union_subset
        · intro x hx
          refine ⟨(hsub hx).1, (hsub hx).2.trans ?_⟩
          exact div_le_div_of_nonneg_right (le_max_left _ _) hsc.le
        · rintro x ⟨hx1, hx2⟩
          refine ⟨lt_of_lt_of_le hsepx hx1, ?_⟩
          rw [le_div_iff₀ hsc]
          have h1 : sc * x ≤ sc * xy.2 := mul_le_mul_of_nonneg_left hx2 hsc.le
          have h2 := le_max_right (ryh : ℝ) (it.yh : ℝ)
          linarith
      have hw : ∃ a' ∈ V₀ ∪ Icc xy.1 xy.2, ∃ b' ∈ V₀ ∪ Icc xy.1 xy.2,
          a' ≤ b' ∧ sc * a' ≤ fx ∧ ((max ry it.yl : ℕ) : ℝ) ≤ sc * b' := by
        rw [Nat.cast_max]
        rcases le_total (ry : ℝ) it.yl with h | h
        · exact ⟨a, Or.inl ha, xy.2, Or.inr ⟨hxy1, le_rfl⟩, hay, hfx, by
            rw [max_eq_right h]; exact hyl⟩
        · exact ⟨a, Or.inl ha, b, Or.inl hb, hab, hfx, by
            rw [max_eq_left h]; exact hry⟩
      have := ih sep fx (max ry it.yl) (max ryh it.yh) (V₀ ∪ Icc xy.1 xy.2) k hc' hp' hsub' hw hk
      rwa [union_assoc] at this
    · -- the interval starts a new chain
      obtain ⟨k', hk', rfl⟩ := Option.map_eq_some_iff.1 hk
      have hryhx : (ryh : ℝ) / sc < xy.1 := by
        rw [div_lt_iff₀ hsc]
        have : (ryh : ℝ) < it.xl := by exact_mod_cast h2
        linarith
      have hsub' : Icc xy.1 xy.2 ⊆
          Ioc ((ryh : ℝ) / sc) (((max ryh it.yh : ℕ) : ℝ) / sc) := by
        rw [Nat.cast_max]
        rintro x ⟨hx1, hx2⟩
        refine ⟨lt_of_lt_of_le hryhx hx1, ?_⟩
        rw [le_div_iff₀ hsc]
        have h1 : sc * x ≤ sc * xy.2 := mul_le_mul_of_nonneg_left hx2 hsc.le
        have h2 := le_max_right (ryh : ℝ) (it.yh : ℝ)
        linarith
      have hw : ∃ a' ∈ Icc xy.1 xy.2, ∃ b' ∈ Icc xy.1 xy.2,
          a' ≤ b' ∧ sc * a' ≤ it.xh ∧ (it.yl : ℝ) ≤ sc * b' :=
        ⟨xy.1, ⟨le_rfl, hxy1⟩, xy.2, ⟨hxy1, le_rfl⟩, hxy1, hxh, hyl⟩
      obtain ⟨hcomp, hsubI⟩ := ih ryh it.xh it.yl (max ryh it.yh) (Icc xy.1 xy.2) k'
        isClosed_Icc isPreconnected_Icc hsub' hw hk'
      have hsepryh : (sep : ℝ) / sc ≤ (ryh : ℝ) / sc :=
        ((hsub ha).1.trans_le (hsub ha).2).le
      have hdisj : Disjoint V₀ (Icc xy.1 xy.2 ∪ ⋃ z ∈ R, Icc z.1 z.2) := by
        rw [Set.disjoint_left]
        intro x hx hx'
        exact not_lt.2 (hsub hx).2 (hsubI hx')
      refine ⟨hcomp.cons hc hp ⟨a, ha⟩ hdisj, ?_⟩
      apply union_subset
      · exact fun x hx => (hsub hx).1
      · exact fun x hx => lt_of_le_of_lt hsepryh (hsubI hx)

/-- Soundness of the sweep for a list of bounds that is already in the order in which it is
swept: the union of the intervals is a disjoint union of `N` closed connected sets. -/
theorem sweep_sweepComps {sc : ℝ} (hsc : 0 < sc) {R : List (ℝ × ℝ)} {B : List Bnd}
    (hRB : List.Forall₂ (IsBnd sc) R B) {N : ℕ} (h : sweep B = some N) :
    SweepComps (⋃ xy ∈ R, Icc xy.1 xy.2) N := by
  cases hRB with
  | nil =>
    simp only [sweep, Option.some.injEq] at h
    subst h
    simpa using sweepComps_empty
  | @cons xy it R B hxy hRB =>
    rw [sweep_biUnion_cons_Icc]
    rw [sweep] at h
    split_ifs at h with h0
    · obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨hxy1, hxl, hxh, hyl, hyh⟩ := hxy
      have hsub : Icc xy.1 xy.2 ⊆ Ioc (((0 : ℕ) : ℝ) / sc) ((it.yh : ℝ) / sc) := by
        rintro x ⟨hx1, hx2⟩
        have h0' : (0 : ℝ) < it.xl := by exact_mod_cast h0
        have h1 : sc * xy.1 ≤ sc * x := mul_le_mul_of_nonneg_left hx1 hsc.le
        have h2 : sc * x ≤ sc * xy.2 := mul_le_mul_of_nonneg_left hx2 hsc.le
        constructor
        · rw [div_lt_iff₀ hsc]
          push_cast
          linarith
        · rw [le_div_iff₀ hsc]
          linarith
      exact (sweepAux_sound hsc hRB 0 it.xh it.yl it.yh (Icc xy.1 xy.2) k isClosed_Icc
        isPreconnected_Icc hsub
        ⟨xy.1, ⟨le_rfl, hxy1⟩, xy.2, ⟨hxy1, le_rfl⟩, hxy1, hxh, hyl⟩ hk).1

/-- Soundness of the sweep: if the sweep of the sorted bounds returns `N`, then the union of the
real intervals has exactly `N` connected components. -/
theorem sweep_sound {sc : ℝ} (hsc : 0 < sc) {R : List (ℝ × ℝ)} {B : List Bnd}
    (hRB : List.Forall₂ (IsBnd sc) R B) {N : ℕ} (h : sweep (msortB B) = some N) :
    numComponents (⋃ xy ∈ R, Icc xy.1 xy.2) = N := by
  have hcomp : Relation.Comp (List.Forall₂ (IsBnd sc)) List.Perm R (msortB B) :=
    ⟨B, hRB, (msortB_perm B).symm⟩
  rw [List.forall₂_comp_perm_eq_perm_comp_forall₂] at hcomp
  obtain ⟨R', hRR', hR'B⟩ := hcomp
  have hU : (⋃ xy ∈ R, Icc xy.1 xy.2) = ⋃ xy ∈ R', Icc xy.1 xy.2 := by
    ext x
    simp only [mem_iUnion, exists_prop]
    exact ⟨fun ⟨xy, h1, h2⟩ => ⟨xy, hRR'.mem_iff.1 h1, h2⟩,
      fun ⟨xy, h1, h2⟩ => ⟨xy, hRR'.mem_iff.2 h1, h2⟩⟩
  rw [hU]
  exact (sweep_sweepComps hsc hR'B h).numComponents_eq

/-! ### Bounds for the flat items -/

/-- Bounds for a product of two intervals from bounds for the factors. -/
theorem flat_isBnd_mul {s t : ℝ} {o xy : ℝ × ℝ} {ob b : Bnd} (ho : IsBnd s o ob)
    (hxy : IsBnd t xy b) (hs : 0 < s) (ht : 0 < t) :
    IsBnd (t * s) (o.1 * xy.1, o.2 * xy.2)
      ⟨ob.xl * b.xl, ob.xh * b.xh, ob.yl * b.yl, ob.yh * b.yh⟩ := by
  obtain ⟨ho1, hoxl, hoxh, hoyl, hoyh⟩ := ho
  obtain ⟨hxy1, hxl, hxh, hyl, hyh⟩ := hxy
  have hoxl0 : (0 : ℝ) ≤ ob.xl := Nat.cast_nonneg _
  have hoyl0 : (0 : ℝ) ≤ ob.yl := Nat.cast_nonneg _
  have hxl0 : (0 : ℝ) ≤ b.xl := Nat.cast_nonneg _
  have hyl0 : (0 : ℝ) ≤ b.yl := Nat.cast_nonneg _
  have ho1' : 0 ≤ o.1 := nonneg_of_mul_nonneg_right (hoxl0.trans hoxl) hs
  have hxy1' : 0 ≤ xy.1 := nonneg_of_mul_nonneg_right (hxl0.trans hxl) ht
  have ho2' : 0 ≤ o.2 := ho1'.trans ho1
  have hxy2' : 0 ≤ xy.2 := hxy1'.trans hxy1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact mul_le_mul ho1 hxy1 hxy1' ho2'
  · change ((ob.xl * b.xl : ℕ) : ℝ) ≤ t * s * (o.1 * xy.1)
    have h := mul_le_mul hoxl hxl hxl0 (hoxl0.trans hoxl)
    push_cast
    linarith
  · change t * s * (o.1 * xy.1) ≤ ((ob.xh * b.xh : ℕ) : ℝ)
    have h := mul_le_mul hoxh hxh (hxl0.trans hxl) ((hoxl0.trans hoxl).trans hoxh)
    push_cast
    linarith
  · change ((ob.yl * b.yl : ℕ) : ℝ) ≤ t * s * (o.2 * xy.2)
    have h := mul_le_mul hoyl hyl hyl0 (hoyl0.trans hoyl)
    push_cast
    linarith
  · change t * s * (o.2 * xy.2) ≤ ((ob.yh * b.yh : ℕ) : ℝ)
    have h := mul_le_mul hoyh hyh (hyl0.trans hyl) ((hoyl0.trans hoyl).trans hoyh)
    push_cast
    linarith

/-- Bounds for the flat items from bounds for the options. -/
theorem flat_isBnd {S : ℕ} (hS : 0 < S) {opts : List (List (ℝ × ℝ))} {optsB : List (List Bnd)}
    (h : List.Forall₂ (List.Forall₂ (IsBnd (S : ℝ))) opts optsB) :
    List.Forall₂ (IsBnd ((S : ℝ) ^ opts.length)) (flatR opts) (flatB optsB) := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  induction h with
  | nil =>
    simp [flatR, flatB, IsBnd]
  | @cons os osB rest restB hos hrest ih =>
    rw [List.length_cons, pow_succ]
    simp only [flatR, flatB]
    refine List.rel_flatMap ih ?_
    intro xy b hxyb
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact hos.imp fun o ob ho => flat_isBnd_mul ho hxyb hS' (pow_pos hS' _)

/-- Soundness of the certified count. -/
theorem count_sound {S : ℕ} (hS : 0 < S) {opts : List (List (ℝ × ℝ))} {optsB : List (List Bnd)}
    (h : List.Forall₂ (List.Forall₂ (IsBnd (S : ℝ))) opts optsB)
    {T : ℝ} (hT : 1 ≤ T) {tLo tHi : ℕ} (htl : (tLo : ℝ) ≤ S * T) (hth : (S : ℝ) * T ≤ tHi)
    {N : ℕ} (hN : countB S tLo tHi optsB = some N) :
    numComponents (⋃ xy ∈ flatR opts, Icc xy.1 (xy.2 * T)) = N := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hpow : (0 : ℝ) < (S : ℝ) ^ opts.length := pow_pos hS' _
  have hflat := flat_isBnd hS h
  have hfinal : List.Forall₂ (IsBnd ((S : ℝ) ^ (opts.length + 1)))
      ((flatR opts).map fun xy => (xy.1, xy.2 * T)) (finalB S tLo tHi (flatB optsB)) := by
    unfold finalB
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine hflat.imp ?_
    rintro xy b ⟨hxy1, hxl, hxh, hyl, hyh⟩
    have hxl0 : (0 : ℝ) ≤ b.xl := Nat.cast_nonneg _
    have hyl0 : (0 : ℝ) ≤ b.yl := Nat.cast_nonneg _
    have htl0 : (0 : ℝ) ≤ tLo := Nat.cast_nonneg _
    have hy0 : 0 ≤ xy.2 := nonneg_of_mul_nonneg_right (hyl0.trans hyl) hpow
    have hST : 0 ≤ (S : ℝ) * T := htl0.trans htl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change xy.1 ≤ xy.2 * T
      nlinarith
    · change ((b.xl * S : ℕ) : ℝ) ≤ (S : ℝ) ^ (opts.length + 1) * xy.1
      have h := mul_le_mul_of_nonneg_right hxl hS'.le
      push_cast
      rw [pow_succ]
      linarith
    · change (S : ℝ) ^ (opts.length + 1) * xy.1 ≤ ((b.xh * S : ℕ) : ℝ)
      have h := mul_le_mul_of_nonneg_right hxh hS'.le
      push_cast
      rw [pow_succ]
      linarith
    · change ((b.yl * tLo : ℕ) : ℝ) ≤ (S : ℝ) ^ (opts.length + 1) * (xy.2 * T)
      have h := mul_le_mul hyl htl htl0 (hyl0.trans hyl)
      push_cast
      rw [pow_succ]
      linarith
    · change (S : ℝ) ^ (opts.length + 1) * (xy.2 * T) ≤ ((b.yh * tHi : ℕ) : ℝ)
      have h := mul_le_mul hyh hth hST ((hyl0.trans hyl).trans hyh)
      push_cast
      rw [pow_succ]
      linarith
  have hU : (⋃ xy ∈ flatR opts, Icc xy.1 (xy.2 * T)) =
      ⋃ xy ∈ (flatR opts).map (fun xy => (xy.1, xy.2 * T)), Icc xy.1 xy.2 := by
    ext x
    simp
  rw [hU]
  exact sweep_sound (pow_pos hS' _) hfinal hN

end DivRanges
