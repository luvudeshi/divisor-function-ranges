/-
The structure theorem: under the hypotheses on the small primes (`OptsValid`), on the large primes
(`LargeOK`) and on the tails, the closure of the range of a multiplicative function is the finite
union of the flat intervals.
-/
import UnitaryRanges.Tail

namespace DivRanges

open Set

section StructureAux

variable {f : ℕ → ℝ}

/-- A real number `> 1` has a square root `> 1`. -/
theorem structure_exists_sqrt_gt_one {ρ : ℝ} (hρ : 1 < ρ) : ∃ ρ₁ : ℝ, 1 < ρ₁ ∧ ρ₁ * ρ₁ = ρ := by
  refine ⟨Real.sqrt ρ, ?_, Real.mul_self_sqrt (by linarith)⟩
  rw [Real.lt_sqrt (by norm_num)]
  simpa using hρ

/-- One step of the chaining argument, on the real side: if `a * L ≤ v ≤ a * U * ρ₁` then
`v` is `ρ₁`-close (from above) to `a * w` for some `w ∈ [L, U]`. -/
theorem structure_step {a v L U ρ₁ : ℝ} (ha : 0 < a) (hρ₁ : 1 ≤ ρ₁) (hv : 0 ≤ v)
    (h1 : a * L ≤ v) (h2 : v ≤ a * U * ρ₁) (hLU : L ≤ U) :
    ∃ w : ℝ, L ≤ w ∧ w ≤ U ∧ a * w ≤ v ∧ v ≤ a * w * ρ₁ := by
  have hva : a * (v / a) = v := by field_simp
  rcases le_total (v / a) U with h | h
  · refine ⟨v / a, ?_, h, hva.le, ?_⟩
    · rw [le_div_iff₀ ha]; linarith
    · rw [hva]; nlinarith
  · refine ⟨U, hLU, le_refl _, ?_, h2⟩
    calc a * U ≤ a * (v / a) := by gcongr
      _ = v := hva

/-- Multiplying a `q`-rough number by a power of the prime `q` gives a `k`-rough number for
every `k < q`, and the two factors are coprime. -/
theorem structure_rough_prime_pow_mul {q k : ℕ} (hq : q.Prime) (hk : k < q) (e : ℕ) {n : ℕ}
    (hn : Rough q n) : Rough k (q ^ e * n) ∧ Nat.Coprime (q ^ e) n := by
  refine ⟨⟨Nat.mul_pos (pow_pos hq.pos e) hn.1, fun p hp hdvd => ?_⟩, ?_⟩
  · rcases (Nat.Prime.dvd_mul hp).mp hdvd with h | h
    · have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h)
      omega
    · exact lt_trans hk (hn.2 p hp h)
  · exact Nat.Coprime.pow_left e
      ((Nat.Prime.coprime_iff_not_dvd hq).mpr fun hdvd => lt_irrefl _ (hn.2 q hq hdvd))

/-- The flat items are positive intervals. -/
theorem structure_flatR_pos {P : ℕ} :
    ∀ {ps : List ℕ} {opts : List (List (ℝ × ℝ))}, List.Forall₂ (OptsValid f P) ps opts →
      ∀ xy ∈ flatR opts, 0 < xy.1 ∧ xy.1 ≤ xy.2 := by
  intro ps opts h
  induction h with
  | nil =>
    intro xy hxy
    simp only [flatR, List.mem_singleton] at hxy
    subst hxy
    exact ⟨zero_lt_one, le_refl _⟩
  | @cons p os ps opts hv _ ih =>
    intro xy hxy
    simp only [flatR, List.mem_flatMap, List.mem_map] at hxy
    obtain ⟨xy', hxy', o, ho, rfl⟩ := hxy
    obtain ⟨h1, h2⟩ := ih xy' hxy'
    obtain ⟨h3, h4⟩ := hv.pos o ho
    exact ⟨mul_pos h3 h1, mul_le_mul h4 h2 h1.le (h3.le.trans h4)⟩

/-- Rough density, inductive form: the values of `f` on the `k`-rough numbers chain the interval
`[1, tail f k]` with steps of ratio at most `tail f M`. -/
theorem structure_rough_dense_aux (hf : IsMul f) (hb : ∃ B : ℝ, ∀ n : ℕ, 0 < n → f n ≤ B) {P : ℕ}
    (hlarge : ∀ q : ℕ, q.Prime → P < q → LargeOK f q) (M : ℕ) :
    ∀ d k : ℕ, P ≤ k → k + d = M → ∀ v : ℝ, 1 ≤ v → v ≤ tail f k → ∀ ρ : ℝ, 1 < ρ →
      ∃ n : ℕ, Rough k n ∧ f n ≤ v ∧ v ≤ f n * tail f M * ρ := by
  have hTM : 1 ≤ tail f M := one_le_tail hf hb M
  intro d
  induction d with
  | zero =>
    intro k _ hkM v hv1 hv2 ρ hρ
    have hk : k = M := by omega
    subst hk
    refine ⟨1, rough_one k, ?_, ?_⟩
    · rw [hf.map_one]; exact hv1
    · rw [hf.map_one, one_mul]
      nlinarith
  | succ d ih =>
    intro k hPk hkM v hv1 hv2 ρ hρ
    have hq : k + 1 + d = M := by omega
    by_cases hprime : (k + 1).Prime
    · obtain ⟨ρ₁, hρ₁, hρ₁sq⟩ := structure_exists_sqrt_gt_one hρ
      have hv2' : v ≤ tail f (k + 1 - 1) := by simpa using hv2
      obtain ⟨e, he1, he2⟩ := hlarge (k + 1) hprime (by omega) v hv1 hv2' ρ₁ hρ₁
      have ha : 1 ≤ f ((k + 1) ^ e) := hf.one_le _ (by positivity)
      have hapos : 0 < f ((k + 1) ^ e) := lt_of_lt_of_le zero_lt_one ha
      have hTq : 1 ≤ tail f (k + 1) := one_le_tail hf hb (k + 1)
      obtain ⟨w, hw1, hw2, hw3, hw4⟩ :=
        structure_step hapos hρ₁.le (by linarith) (by linarith) he2 hTq
      obtain ⟨n', hn', h1, h2⟩ := ih (k + 1) (by omega) hq w hw1 hw2 ρ₁ hρ₁
      obtain ⟨hr, hcop⟩ := structure_rough_prime_pow_mul hprime (Nat.lt_succ_self k) e hn'
      have hρ₁pos : 0 < ρ₁ := by linarith
      refine ⟨(k + 1) ^ e * n', hr, ?_, ?_⟩
      · rw [hf.map_mul _ _ hcop]
        exact le_trans (mul_le_mul_of_nonneg_left h1 hapos.le) hw3
      · rw [hf.map_mul _ _ hcop]
        calc v ≤ f ((k + 1) ^ e) * w * ρ₁ := hw4
          _ ≤ f ((k + 1) ^ e) * (f n' * tail f M * ρ₁) * ρ₁ := by gcongr
          _ = f ((k + 1) ^ e) * f n' * tail f M * ρ := by rw [← hρ₁sq]; ring
    · have hEq : tail f k = tail f (k + 1) := by
        have h := tail_pred_eq (f := f) hprime
        simpa using h
      obtain ⟨n, hn, h1, h2⟩ := ih (k + 1) (by omega) hq v hv1 (hEq ▸ hv2) ρ hρ
      exact ⟨n, hn.mono (Nat.le_succ k), h1, h2⟩

/-- Rough density: the values of `f` on the `P`-rough numbers are dense in `[1, tail f P]`
(in the multiplicative sense, from below). -/
theorem structure_rough_dense (hf : IsMul f) (hb : ∃ B : ℝ, ∀ n : ℕ, 0 < n → f n ≤ B) {P : ℕ}
    (hlarge : ∀ q : ℕ, q.Prime → P < q → LargeOK f q)
    (hsmall : ∀ ρ : ℝ, 1 < ρ → ∃ M : ℕ, tail f M ≤ ρ) :
    ∀ v : ℝ, 1 ≤ v → v ≤ tail f P → ∀ ρ : ℝ, 1 < ρ →
      ∃ n : ℕ, Rough P n ∧ f n ≤ v ∧ v ≤ f n * ρ := by
  intro v hv1 hv2 ρ hρ
  obtain ⟨ρ₁, hρ₁, hρ₁sq⟩ := structure_exists_sqrt_gt_one hρ
  obtain ⟨M₀, hM₀⟩ := hsmall ρ₁ hρ₁
  have hM : tail f (max M₀ P) ≤ ρ₁ := (tail_anti hb (le_max_left M₀ P)).trans hM₀
  obtain ⟨n, hn, h1, h2⟩ := structure_rough_dense_aux hf hb hlarge (max M₀ P) (max M₀ P - P) P
    le_rfl (by have := le_max_right M₀ P; omega) v hv1 hv2 ρ₁ hρ₁
  refine ⟨n, hn, h1, ?_⟩
  have hfn : 0 ≤ f n := le_trans zero_le_one (hf.one_le n hn.1)
  have hρ₁pos : 0 < ρ₁ := by linarith
  calc v ≤ f n * tail f (max M₀ P) * ρ₁ := h2
    _ ≤ f n * ρ₁ * ρ₁ := by gcongr
    _ = f n * ρ := by rw [mul_assoc, hρ₁sq]

/-- Filling: every point of a flat interval `[x, y * tail f P]` is approximated from below (in
the multiplicative sense) by values of `f`. -/
theorem structure_fill (hf : IsMul f) (hb : ∃ B : ℝ, ∀ n : ℕ, 0 < n → f n ≤ B) {P : ℕ}
    (hlarge : ∀ q : ℕ, q.Prime → P < q → LargeOK f q)
    (hsmall : ∀ ρ : ℝ, 1 < ρ → ∃ M : ℕ, tail f M ≤ ρ) :
    ∀ {ps : List ℕ} {opts : List (List (ℝ × ℝ))}, List.Forall₂ (OptsValid f P) ps opts →
      ps.Nodup → (∀ p ∈ ps, p.Prime ∧ p ≤ P) →
      ∀ xy ∈ flatR opts, ∀ v : ℝ, xy.1 ≤ v → v ≤ xy.2 * tail f P → ∀ ρ : ℝ, 1 < ρ →
        ∃ n : ℕ, 0 < n ∧ (∀ r : ℕ, r.Prime → r ∣ n → r ∈ ps ∨ P < r) ∧
          f n ≤ v ∧ v ≤ f n * ρ := by
  intro ps opts h
  induction h with
  | nil =>
    intro _ _ xy hxy v hv1 hv2 ρ hρ
    simp only [flatR, List.mem_singleton] at hxy
    subst hxy
    obtain ⟨n, hn, h1, h2⟩ :=
      structure_rough_dense hf hb hlarge hsmall v hv1 (by simpa using hv2) ρ hρ
    exact ⟨n, hn.1, fun r hr hdvd => Or.inr (hn.2 r hr hdvd), h1, h2⟩
  | @cons p os ps opts hv hrest ih =>
    intro hnd hps xy hxy v hv1 hv2 ρ hρ
    simp only [flatR, List.mem_flatMap, List.mem_map] at hxy
    obtain ⟨xy', hxy', o, ho, rfl⟩ := hxy
    dsimp only at hv1 hv2
    obtain ⟨hx'pos, hx'y'⟩ := structure_flatR_pos hrest xy' hxy'
    obtain ⟨hopos, hole⟩ := hv.pos o ho
    have hnd' : ps.Nodup := (List.nodup_cons.mp hnd).2
    have hpnot : p ∉ ps := (List.nodup_cons.mp hnd).1
    have hps' : ∀ p' ∈ ps, p'.Prime ∧ p' ≤ P := fun p' hp' =>
      hps p' (List.mem_cons_of_mem _ hp')
    obtain ⟨hpprime, hpP⟩ := hps p List.mem_cons_self
    have hT : 1 ≤ tail f P := one_le_tail hf hb P
    obtain ⟨ρ₁, hρ₁, hρ₁sq⟩ := structure_exists_sqrt_gt_one hρ
    have hρ₁pos : 0 < ρ₁ := by linarith
    have hy'pos : 0 < xy'.2 := lt_of_lt_of_le hx'pos hx'y'
    have hvpos : 0 < v := lt_of_lt_of_le (mul_pos hopos hx'pos) hv1
    -- the fill step for the prime `p`
    have hY : tail f P ≤ xy'.2 * tail f P / xy'.1 := by
      rw [le_div_iff₀ hx'pos]
      nlinarith
    have hvx1 : o.1 ≤ v / xy'.1 := by
      rw [le_div_iff₀ hx'pos]; exact hv1
    have hvx2 : v / xy'.1 ≤ o.2 * (xy'.2 * tail f P / xy'.1) := by
      rw [div_le_iff₀ hx'pos]
      have h : o.2 * (xy'.2 * tail f P / xy'.1) * xy'.1 = o.2 * xy'.2 * tail f P := by
        field_simp
      rw [h]; exact hv2
    obtain ⟨e, he1, he2⟩ :=
      hv.fill o ho (xy'.2 * tail f P / xy'.1) hY (v / xy'.1) hvx1 hvx2 ρ₁ hρ₁
    have ha : 1 ≤ f (p ^ e) := hf.one_le _ (pow_pos hpprime.pos e)
    have hapos : 0 < f (p ^ e) := lt_of_lt_of_le zero_lt_one ha
    have he1' : f (p ^ e) * xy'.1 ≤ v := by
      rwa [le_div_iff₀ hx'pos] at he1
    have he2' : v ≤ f (p ^ e) * (xy'.2 * tail f P) * ρ₁ := by
      rw [div_le_iff₀ hx'pos] at he2
      have h : f (p ^ e) * (xy'.2 * tail f P / xy'.1) * ρ₁ * xy'.1 =
          f (p ^ e) * (xy'.2 * tail f P) * ρ₁ := by
        field_simp
      rwa [h] at he2
    have hLU : xy'.1 ≤ xy'.2 * tail f P := by nlinarith
    obtain ⟨w, hw1, hw2, hw3, hw4⟩ := structure_step hapos hρ₁.le hvpos.le he1' he2' hLU
    obtain ⟨n', hn'pos, hfac, h1, h2⟩ := ih hnd' hps' xy' hxy' w hw1 hw2 ρ₁ hρ₁
    have hpn' : ¬ p ∣ n' := by
      intro hdvd
      rcases hfac p hpprime hdvd with h | h
      · exact hpnot h
      · omega
    have hcop : Nat.Coprime (p ^ e) n' :=
      Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hpprime).mpr hpn')
    refine ⟨p ^ e * n', Nat.mul_pos (pow_pos hpprime.pos e) hn'pos, ?_, ?_, ?_⟩
    · intro r hr hdvd
      rcases (Nat.Prime.dvd_mul hr).mp hdvd with h | h
      · have hrp : r = p := (Nat.prime_dvd_prime_iff_eq hr hpprime).mp (hr.dvd_of_dvd_pow h)
        exact Or.inl (hrp ▸ List.mem_cons_self)
      · rcases hfac r hr h with h' | h'
        · exact Or.inl (List.mem_cons_of_mem _ h')
        · exact Or.inr h'
    · rw [hf.map_mul _ _ hcop]
      exact le_trans (mul_le_mul_of_nonneg_left h1 hapos.le) hw3
    · rw [hf.map_mul _ _ hcop]
      calc v ≤ f (p ^ e) * w * ρ₁ := hw4
        _ ≤ f (p ^ e) * (f n' * ρ₁) * ρ₁ := by gcongr
        _ = f (p ^ e) * f n' * ρ := by rw [← hρ₁sq]; ring

/-- Cover: every value `f n` lies in `[x * f n', y * f n']` for some flat item `(x, y)` and some
`n'` without prime factors in `ps`. -/
theorem structure_cover (hf : IsMul f) {P : ℕ} :
    ∀ {ps : List ℕ} {opts : List (List (ℝ × ℝ))}, List.Forall₂ (OptsValid f P) ps opts →
      (∀ p ∈ ps, p.Prime) →
      ∀ n : ℕ, 0 < n → ∃ xy ∈ flatR opts, ∃ n' : ℕ, 0 < n' ∧ (∀ p ∈ ps, ¬ p ∣ n') ∧
        (∀ r : ℕ, r.Prime → r ∣ n' → r ∣ n) ∧ xy.1 * f n' ≤ f n ∧ f n ≤ xy.2 * f n' := by
  intro ps opts h
  induction h with
  | nil =>
    intro _ n hn
    exact ⟨(1, 1), by simp [flatR], n, hn, by simp, fun r _ h => h, by simp, by simp⟩
  | @cons p os ps opts hv hrest ih =>
    intro hps n hn
    have hpprime : p.Prime := hps p List.mem_cons_self
    obtain ⟨e, n₁, hpn₁, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hpprime.ne_one
    have hn₁pos : 0 < n₁ := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hn
    obtain ⟨o, ho, ho1, ho2⟩ := hv.cover e
    obtain ⟨hopos, hole⟩ := hv.pos o ho
    obtain ⟨xy', hxy', n', hn'pos, hnodvd, hdvd, h1, h2⟩ :=
      ih (fun p' hp' => hps p' (List.mem_cons_of_mem _ hp')) n₁ hn₁pos
    obtain ⟨hx'pos, hx'y'⟩ := structure_flatR_pos hrest xy' hxy'
    have hcop : Nat.Coprime (p ^ e) n₁ :=
      Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hpprime).mpr hpn₁)
    have hfn' : 0 ≤ f n' := le_trans zero_le_one (hf.one_le n' hn'pos)
    refine ⟨(o.1 * xy'.1, o.2 * xy'.2), ?_, n', hn'pos, ?_, ?_, ?_, ?_⟩
    · simp only [flatR, List.mem_flatMap, List.mem_map]
      exact ⟨xy', hxy', o, ho, rfl⟩
    · intro p' hp'
      rcases List.mem_cons.mp hp' with h | h
      · rw [h]
        exact fun hd => hpn₁ (hdvd _ hpprime hd)
      · exact hnodvd p' h
    · exact fun r hr hd => Dvd.dvd.mul_left (hdvd r hr hd) _
    · rw [hf.map_mul _ _ hcop]
      calc o.1 * xy'.1 * f n' = o.1 * (xy'.1 * f n') := mul_assoc _ _ _
        _ ≤ f (p ^ e) * f n₁ :=
          mul_le_mul ho1 h1 (mul_nonneg hx'pos.le hfn') (hopos.le.trans ho1)
    · rw [hf.map_mul _ _ hcop]
      calc f (p ^ e) * f n₁ ≤ o.2 * (xy'.2 * f n') :=
          mul_le_mul ho2 h2 (le_trans zero_le_one (hf.one_le n₁ hn₁pos)) (hopos.le.trans hole)
        _ = o.2 * xy'.2 * f n' := (mul_assoc _ _ _).symm

end StructureAux

/-- **Structure theorem.** -/
theorem closure_posRange_eq {f : ℕ → ℝ} (hf : IsMul f)
    (hb : ∃ B : ℝ, ∀ n : ℕ, 0 < n → f n ≤ B)
    {P : ℕ} {ps : List ℕ} {opts : List (List (ℝ × ℝ))}
    (hnd : ps.Nodup) (hps : ∀ p ∈ ps, p.Prime ∧ p ≤ P)
    (hall : ∀ p : ℕ, p.Prime → p ≤ P → p ∈ ps)
    (hopts : List.Forall₂ (OptsValid f P) ps opts)
    (hlarge : ∀ q : ℕ, q.Prime → P < q → LargeOK f q)
    (hsmall : ∀ ρ : ℝ, 1 < ρ → ∃ M : ℕ, tail f M ≤ ρ) :
    closure (posRange f) = ⋃ xy ∈ flatR opts, Icc xy.1 (xy.2 * tail f P) := by
  have hps' : ∀ p ∈ ps, p.Prime := fun p hp => (hps p hp).1
  apply Set.Subset.antisymm
  · apply closure_minimal
    · rintro _ ⟨n, hn, rfl⟩
      obtain ⟨xy, hxy, n', hn'pos, hnodvd, -, h1, h2⟩ := structure_cover hf hopts hps' n hn
      obtain ⟨hxpos, hxy'⟩ := structure_flatR_pos hopts xy hxy
      have hrough : Rough P n' := by
        refine ⟨hn'pos, fun p hp hdvd => ?_⟩
        by_contra hlt
        exact hnodvd p (hall p hp (not_lt.mp hlt)) hdvd
      have hf1 : 1 ≤ f n' := hf.one_le n' hn'pos
      have hf2 : f n' ≤ tail f P := le_tail hb hrough
      have hypos : 0 < xy.2 := lt_of_lt_of_le hxpos hxy'
      refine Set.mem_iUnion₂.mpr ⟨xy, hxy, ?_, ?_⟩
      · calc xy.1 = xy.1 * 1 := (mul_one _).symm
          _ ≤ xy.1 * f n' := by gcongr
          _ ≤ f n := h1
      · calc f n ≤ xy.2 * f n' := h2
          _ ≤ xy.2 * tail f P := by gcongr
    · exact Set.Finite.isClosed_biUnion (List.finite_toSet (flatR opts)) (fun _ _ => isClosed_Icc)
  · intro v hv
    obtain ⟨xy, hxy, hv1, hv2⟩ := Set.mem_iUnion₂.mp hv
    obtain ⟨hxpos, hxy'⟩ := structure_flatR_pos hopts xy hxy
    have hvpos : 0 < v := lt_of_lt_of_le hxpos hv1
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hρpos : 0 < ε / (2 * v) := by positivity
    have hρ : 1 < 1 + ε / (2 * v) := by linarith
    obtain ⟨n, hn, -, h1, h2⟩ :=
      structure_fill hf hb hlarge hsmall hopts hnd hps xy hxy v hv1 hv2 _ hρ
    refine ⟨f n, ⟨n, hn, rfl⟩, ?_⟩
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    have hfn : 0 < f n := lt_of_lt_of_le zero_lt_one (hf.one_le n hn)
    have h3 : f n * (ε / (2 * v)) ≤ v * (ε / (2 * v)) := by gcongr
    have h4 : v * (ε / (2 * v)) = ε / 2 := by field_simp
    linarith

end DivRanges
