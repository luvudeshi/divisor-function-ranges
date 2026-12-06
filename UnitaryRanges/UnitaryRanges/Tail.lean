/-
Basic properties of rough numbers and of the tails `tail f k = sup {f n : n is k-rough}`.
-/
import UnitaryRanges.Defs

namespace DivRanges

open Set

variable {f : ℕ → ℝ}

theorem rough_one (k : ℕ) : Rough k 1 := by
  refine ⟨Nat.one_pos, fun p hp hdvd => ?_⟩
  exact absurd (Nat.dvd_one.mp hdvd) hp.ne_one

theorem Rough.mono {k k' n : ℕ} (h : k ≤ k') (hn : Rough k' n) : Rough k n := by
  exact ⟨hn.1, fun p hp hdvd => lt_of_le_of_lt h (hn.2 p hp hdvd)⟩

theorem bddAbove_rough (hb : ∃ B : ℝ, ∀ n : ℕ, 0 < n → f n ≤ B) (k : ℕ) :
    BddAbove (f '' {n | Rough k n}) := by
  obtain ⟨B, hB⟩ := hb
  refine ⟨B, ?_⟩
  rintro _ ⟨n, hn, rfl⟩
  exact hB n hn.1

theorem le_tail (hb : ∃ B : ℝ, ∀ n : ℕ, 0 < n → f n ≤ B) {k n : ℕ} (hn : Rough k n) :
    f n ≤ tail f k := by
  exact le_csSup (bddAbove_rough hb k) ⟨n, hn, rfl⟩

theorem tail_le_of_forall {k : ℕ} {C : ℝ} (h : ∀ n : ℕ, Rough k n → f n ≤ C) : tail f k ≤ C := by
  refine csSup_le ⟨f 1, 1, rough_one k, rfl⟩ ?_
  rintro _ ⟨n, hn, rfl⟩
  exact h n hn

theorem one_le_tail (hf : IsMul f) (hb : ∃ B : ℝ, ∀ n : ℕ, 0 < n → f n ≤ B) (k : ℕ) :
    1 ≤ tail f k := by
  have h : f 1 ≤ tail f k := le_tail hb (rough_one k)
  rwa [hf.map_one] at h

theorem tail_anti (hb : ∃ B : ℝ, ∀ n : ℕ, 0 < n → f n ≤ B) {k k' : ℕ} (h : k ≤ k') :
    tail f k' ≤ tail f k := by
  exact tail_le_of_forall fun n hn => le_tail hb (hn.mono h)

/-- If `k` is not prime, the `(k-1)`-rough numbers are exactly the `k`-rough numbers. -/
theorem tail_pred_eq {k : ℕ} (hk : ¬ k.Prime) : tail f (k - 1) = tail f k := by
  have hset : {n | Rough (k - 1) n} = {n | Rough k n} := by
    ext n
    constructor
    · rintro ⟨hn, h⟩
      refine ⟨hn, fun p hp hdvd => ?_⟩
      have h1 : k - 1 < p := h p hp hdvd
      have h2 : p ≠ k := fun hpk => hk (hpk ▸ hp)
      omega
    · intro hn
      exact Rough.mono (Nat.sub_le k 1) hn
  unfold tail
  rw [hset]

/-- Peeling off the prime `q`. -/
theorem tail_pred_le (hf : IsMul f) (hb : ∃ B : ℝ, ∀ n : ℕ, 0 < n → f n ≤ B) {q : ℕ}
    (hq : q.Prime) {ω : ℝ} (hω : ∀ e : ℕ, f (q ^ e) ≤ ω) : tail f (q - 1) ≤ ω * tail f q := by
  refine tail_le_of_forall fun n hn => ?_
  obtain ⟨e, n', hqn', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.1.ne' q hq.ne_one
  have hn'pos : 0 < n' := Nat.pos_of_ne_zero fun h0 => by
    have h := hn.1
    simp [h0] at h
  have hn' : Rough q n' := by
    refine ⟨hn'pos, fun p hp hdvd => ?_⟩
    have h1 : q - 1 < p := hn.2 p hp (Dvd.dvd.mul_left hdvd _)
    have h2 : p ≠ q := fun hpq => hqn' (hpq ▸ hdvd)
    omega
  have hcop : Nat.Coprime (q ^ e) n' :=
    Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqn')
  rw [hf.map_mul _ _ hcop]
  have h1 : (0 : ℝ) ≤ f n' := le_trans zero_le_one (hf.one_le n' hn'pos)
  have h2 : (0 : ℝ) ≤ ω :=
    le_trans (le_trans zero_le_one (hf.one_le (q ^ 0) (by simp))) (hω 0)
  exact mul_le_mul (hω e) (le_tail hb hn') h1 h2

end DivRanges
