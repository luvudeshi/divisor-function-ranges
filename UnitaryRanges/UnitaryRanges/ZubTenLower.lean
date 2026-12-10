/-
The lower bounds `N*(-r) ≥ 9` and `N*(-r) ≥ 11`.

Let `r ≥ 5/2`, `f = σ*_{-r}`, `u = 2^(-r)`, `v = 3^(-r)`, `w = 5^(-r)`, `x = 7^(-r)`,
`T = tail f 5` and `T' = tail f 7`.  For such `r` the primes `5` and `7` are mighty, so the six
intervals `G_D`, `G_F`, `G_A`, `G_B`, `G_C`, `G_E` of `ZubLower.lean` and `ZubSixLower.lean`
contain no value of `f`.  Moreover `(1 + w²)(1 + x²) T' < 1 + x` and
`(1 + u³)(1 + w) T' < 1 + u²` (see `ZubTenMighty.lean`), and therefore the two intervals

* `G_84 = (max ((1 + u²)(1 + v)(1 + w²)(1 + x²) T') ((1 + u³)(1 + v)(1 + w) T),
    (1 + u²)(1 + v)(1 + x))`,
* `G_42 = ((1 + u)(1 + v)(1 + w²)(1 + x²) T', (1 + u)(1 + v)(1 + x))`

are nonempty and contain no value of `f` either.  The eight gaps are ordered as
`G_84 < G_D < G_F < G_A < G_B < G_42 < G_C < G_E` and they separate the nine values
`f 1 < f 84 < f 60 < f 420 < f 2 < f 6 < f 42 < f 30 < f 210`.  Hence the closure of the range of
`f` has at least nine connected components.

If in addition `(1 + v²)(1 + w²) T < 1 + w`, then the two further intervals

* `G_20 = ((1 + u²)(1 + v²)(1 + w²) T, (1 + u²)(1 + w))`,
* `G_10 = ((1 + u)(1 + v²)(1 + w²) T, (1 + u)(1 + w))`

are nonempty, and they contain no value of `f`.  The ten gaps are ordered as
`G_20 < G_84 < G_D < G_F < G_A < G_10 < G_B < G_42 < G_C < G_E` and they separate the eleven
values `f 1 < f 20 < f 84 < f 60 < f 420 < f 2 < f 10 < f 6 < f 42 < f 30 < f 210`.  Hence the
closure of the range of `f` has at least eleven connected components.
-/
import UnitaryRanges.ZubSixLower
import UnitaryRanges.ZubTenMighty

namespace DivRanges

/-! ### The inequalities between real numbers -/

/-- The numerical hypotheses on `u = 2^(-r)`, `v = 3^(-r)`, `w = 5^(-r)`, `x = 7^(-r)`,
`T = tail f 5` and `T' = tail f 7` for the lower bound `9`: the hypotheses of `ZubSixLower.lean`
(in particular, the primes `5` and `7` are mighty) and two further strict inequalities. -/
structure NineLowerHyp (u v w x T T' : ℝ) : Prop where
  h6 : SixLowerHyp u v w x T T'
  hK7 : (1 + w ^ 2) * ((1 + x ^ 2) * T') < 1 + x
  hK4 : (1 + u ^ 3) * (1 + w) * T < (1 + u ^ 2) * (1 + x)

/-- The numerical hypotheses for the lower bound `11`: those of `NineLowerHyp`, the bound
`u² ≤ v/2`, and the inequality `(1 + v²)(1 + w²) T < 1 + w`. -/
structure TenLowerHyp (u v w x T T' : ℝ) : Prop where
  h9 : NineLowerHyp u v w x T T'
  uu_le_v : u ^ 2 ≤ 1 / 2 * v
  hS : (1 + v ^ 2) * (1 + w ^ 2) * T < 1 + w

/-- `(1 + u²)(1 + w) ≤ 1 + v` if `u² ≤ v/2`. -/
theorem tenLower_S5 {u v w T : ℝ} (h5 : ZubLowerHyp u v w T) (huv : u ^ 2 ≤ 1 / 2 * v) :
    (1 + u ^ 2) * (1 + w) ≤ 1 + v := by
  have hv0 := h5.v0
  have hw0 := h5.w0
  have hw1 : w ≤ 3 / 100 := by linarith [h5.w_le_u, h5.u_le]
  have h1 : u ^ 2 * w ≤ 1 / 2 * v * (3 / 100) :=
    mul_le_mul huv hw1 hw0.le (by positivity)
  nlinarith [huv, h5.w_le_v]

/-! ### The four new gaps

Each of the following four intervals contains no value of `f`; this does not depend on the
inequality `(1 + v²)(1 + w²) T < 1 + w`, which is used only to see that the intervals `G_20` and
`G_10` are nonempty.  In the following four lemmas `A`, `B`, `C` are the local factors at `2`, `3`, `5` and `N` is the
value at the 5-rough part (see `sixLower_rough`). -/

/-- The gap `G_20` between `(1 + u²)(1 + v²)(1 + w²) T` and `(1 + u²)(1 + w)`. -/
theorem tenLower_gap20 {u v w T A B C N : ℝ} (h5 : ZubLowerHyp u v w T)
    (huv : u ^ 2 ≤ 1 / 2 * v)
    (hA : A = 1 + u ∨ A = 1 + u ^ 2 ∨ (1 ≤ A ∧ A ≤ 1 + u ^ 3))
    (hB : B = 1 + v ∨ (1 ≤ B ∧ B ≤ 1 + v ^ 2))
    (hC : C = 1 + w ∨ (1 ≤ C ∧ C ≤ 1 + w ^ 2)) (hN : 1 ≤ N ∧ N ≤ T) :
    A * B * C * N ≤ (1 + u ^ 2) * (1 + v ^ 2) * (1 + w ^ 2) * T ∨
      (1 + u ^ 2) * (1 + w) ≤ A * B * C * N := by
  have hu0 := h5.u0
  have hv0 := h5.v0
  have hw0 := h5.w0
  have hT1 := h5.T1
  have hu1 : u ≤ 1 := by linarith [h5.u_le]
  have hv1 : v ≤ 1 := by linarith [h5.v_le, h5.u_le]
  have hw1 : w ≤ 1 := by linarith [h5.w_le_u, h5.u_le]
  have hwv : w ≤ v := by linarith [h5.w_le_v]
  obtain ⟨hB1, hB2⟩ := zubLower_bounds hv0 hv1 hB
  obtain ⟨hC1, hC2⟩ := zubLower_bounds hw0 hw1 hC
  obtain ⟨hN1, hN2⟩ := hN
  have hu2 : (0 : ℝ) ≤ u ^ 2 := sq_nonneg u
  have hv2 : (0 : ℝ) ≤ v ^ 2 := sq_nonneg v
  rcases hA with rfl | rfl | ⟨hA1, hA3⟩
  · -- `2 ∥ n`: the value is at least `1 + u`, which is above the gap `G_A`
    right
    have h1 : (1 + u ^ 2) * (1 + w) ≤ (1 + u ^ 2) * (1 + v) * (1 + w) * T := by
      calc (1 + u ^ 2) * (1 + w) = (1 + u ^ 2) * 1 * (1 + w) * 1 := by ring
        _ ≤ (1 + u ^ 2) * (1 + v) * (1 + w) * T :=
          zubLower_mul4 (by linarith) zero_le_one (by linarith) zero_le_one le_rfl
            (by linarith) le_rfl hT1
    have h2 : 1 + u ≤ (1 + u) * B * C * N := by
      calc 1 + u = (1 + u) * 1 * 1 * 1 := by ring
        _ ≤ (1 + u) * B * C * N :=
          zubLower_mul4 (by linarith) zero_le_one zero_le_one zero_le_one le_rfl hB1 hC1 hN1
    linarith [zubLower_keyA h5]
  · -- `4 ∥ n`
    rcases hB with rfl | ⟨-, hB2'⟩
    · -- `4 ∥ n`, `3 ∥ n`
      right
      calc (1 + u ^ 2) * (1 + w) = (1 + u ^ 2) * (1 + w) * 1 * 1 := by ring
        _ ≤ (1 + u ^ 2) * (1 + v) * C * N :=
          zubLower_mul4 (by linarith) (by linarith) zero_le_one zero_le_one le_rfl
            (by linarith) hC1 hN1
    · rcases hC with rfl | ⟨-, hC2'⟩
      · -- `4 ∥ n`, not `3 ∥ n`, `5 ∥ n`
        right
        calc (1 + u ^ 2) * (1 + w) = (1 + u ^ 2) * 1 * (1 + w) * 1 := by ring
          _ ≤ (1 + u ^ 2) * B * (1 + w) * N :=
            zubLower_mul4 (by linarith) zero_le_one (by linarith) zero_le_one le_rfl hB1
              le_rfl hN1
      · -- `4 ∥ n`, not `3 ∥ n`, not `5 ∥ n`
        left
        exact zubLower_mul4 (by linarith) (by linarith) (by linarith) (by linarith)
          le_rfl hB2' hC2' hN2
  · -- `n` odd or `8 ∣ n`
    rcases hB with rfl | ⟨-, hB2'⟩
    · -- `3 ∥ n`: the value is at least `1 + v`
      right
      have h2 : 1 + v ≤ A * (1 + v) * C * N := by
        calc 1 + v = 1 * (1 + v) * 1 * 1 := by ring
          _ ≤ A * (1 + v) * C * N :=
            zubLower_mul4 zero_le_one (by linarith) zero_le_one zero_le_one hA1 le_rfl hC1 hN1
      linarith [tenLower_S5 h5 huv]
    · -- not `3 ∥ n`: use (E3)
      left
      calc A * B * C * N ≤ (1 + u ^ 3) * (1 + v ^ 2) * (1 + w) * T :=
            zubLower_mul4 (by linarith) (by linarith) (by linarith) (by linarith)
              hA3 hB2' hC2 hN2
        _ = (1 + u ^ 3) * (1 + w) * ((1 + v ^ 2) * T) := by ring
        _ ≤ (1 + u ^ 2) * (1 + w ^ 2) * ((1 + v ^ 2) * T) :=
            mul_le_mul_of_nonneg_right (zubLower_E3 h5) (by positivity)
        _ = (1 + u ^ 2) * (1 + v ^ 2) * (1 + w ^ 2) * T := by ring

/-- The gap `G_84` between the larger of the numbers `(1 + u²)(1 + v)(1 + w²)(1 + x²) T'` and
`(1 + u³)(1 + v)(1 + w) T`, and the number `(1 + u²)(1 + v)(1 + x)`. -/
theorem tenLower_gap84 {u v w x T T' A B C N : ℝ} (h : NineLowerHyp u v w x T T')
    (hA : A = 1 + u ∨ A = 1 + u ^ 2 ∨ (1 ≤ A ∧ A ≤ 1 + u ^ 3))
    (hB : B = 1 + v ∨ (1 ≤ B ∧ B ≤ 1 + v ^ 2))
    (hC : C = 1 + w ∨ (1 ≤ C ∧ C ≤ 1 + w ^ 2)) (hN : 1 ≤ N ∧ N ≤ T)
    (hN' : (1 + x ≤ N ∨ N ≤ (1 + x ^ 2) * T') ∧ 1 ≤ N ∧ N ≤ (1 + x) * T') :
    A * B * C * N ≤ max ((1 + u ^ 2) * (1 + v) * (1 + w ^ 2) * ((1 + x ^ 2) * T'))
        ((1 + u ^ 3) * (1 + v) * (1 + w) * T) ∨
      (1 + u ^ 2) * (1 + v) * (1 + x) ≤ A * B * C * N := by
  have h5 := h.h6.h5
  have hu0 := h5.u0
  have hv0 := h5.v0
  have hw0 := h5.w0
  have hx0 := h.h6.x0
  have hT1 := h5.T1
  have hT1' := h.h6.T1'
  have hu1 : u ≤ 1 := by linarith [h5.u_le]
  have hv1 : v ≤ 1 := by linarith [h5.v_le, h5.u_le]
  have hw1 : w ≤ 1 := by linarith [h5.w_le_u, h5.u_le]
  have hxw : x ≤ w := by linarith [h.h6.x_le_w]
  obtain ⟨hB1, hB2⟩ := zubLower_bounds hv0 hv1 hB
  obtain ⟨hC1, hC2⟩ := zubLower_bounds hw0 hw1 hC
  obtain ⟨hN1, hN2⟩ := hN
  obtain ⟨hN'', -, -⟩ := hN'
  have hu2 : (0 : ℝ) ≤ u ^ 2 := sq_nonneg u
  have hw2 : (0 : ℝ) ≤ w ^ 2 := sq_nonneg w
  have hxT : 1 ≤ (1 + x ^ 2) * T' :=
    one_le_mul_of_one_le_of_one_le (by linarith [sq_nonneg x]) hT1'
  rcases hA with rfl | rfl | ⟨hA1, hA3⟩
  · -- `2 ∥ n`: the value is at least `1 + u`, which is above the gap `G_A`
    right
    have h1 : (1 + u ^ 2) * (1 + v) * (1 + x) ≤ (1 + u ^ 2) * (1 + v) * (1 + w) * T := by
      calc (1 + u ^ 2) * (1 + v) * (1 + x) = (1 + u ^ 2) * (1 + v) * (1 + x) * 1 := by ring
        _ ≤ (1 + u ^ 2) * (1 + v) * (1 + w) * T :=
          zubLower_mul4 (by linarith) (by linarith) (by linarith) zero_le_one le_rfl le_rfl
            (by linarith) hT1
    have h2 : 1 + u ≤ (1 + u) * B * C * N := by
      calc 1 + u = (1 + u) * 1 * 1 * 1 := by ring
        _ ≤ (1 + u) * B * C * N :=
          zubLower_mul4 (by linarith) zero_le_one zero_le_one zero_le_one le_rfl hB1 hC1 hN1
    linarith [zubLower_keyA h5]
  · -- `4 ∥ n`
    rcases hB with rfl | ⟨-, hB2'⟩
    · rcases hC with rfl | ⟨-, hC2'⟩
      · -- `4 ∥ n`, `3 ∥ n`, `5 ∥ n`
        right
        calc (1 + u ^ 2) * (1 + v) * (1 + x) = (1 + u ^ 2) * (1 + v) * (1 + x) * 1 := by ring
          _ ≤ (1 + u ^ 2) * (1 + v) * (1 + w) * N :=
            zubLower_mul4 (by linarith) (by linarith) (by linarith) zero_le_one le_rfl le_rfl
              (by linarith) hN1
      · rcases hN'' with hN'' | hN''
        · -- `4 ∥ n`, `3 ∥ n`, not `5 ∥ n`, `7 ∥ n`
          right
          calc (1 + u ^ 2) * (1 + v) * (1 + x) = (1 + u ^ 2) * (1 + v) * 1 * (1 + x) := by ring
            _ ≤ (1 + u ^ 2) * (1 + v) * C * N :=
              zubLower_mul4 (by linarith) (by linarith) zero_le_one (by linarith) le_rfl le_rfl
                hC1 hN''
        · -- `4 ∥ n`, `3 ∥ n`, not `5 ∥ n`, not `7 ∥ n`
          left
          exact le_max_of_le_left
            (zubLower_mul4 (by linarith) (by linarith) (by linarith) (by linarith)
              le_rfl le_rfl hC2' hN'')
    · -- `4 ∥ n`, not `3 ∥ n`: the value is below `(1 + u²)(1 + v)`
      left
      have h1 : (1 + u ^ 2) * B * C * N ≤ (1 + u ^ 2) * (1 + v ^ 2) * (1 + w) * T :=
        zubLower_mul4 (by linarith) (by linarith) (by linarith) (by linarith)
          le_rfl hB2' hC2 hN2
      have h2 : (1 + u ^ 2) * (1 + v ^ 2) * (1 + w) * T ≤ (1 + u ^ 2) * (1 + v) := by
        calc (1 + u ^ 2) * (1 + v ^ 2) * (1 + w) * T
            = (1 + u ^ 2) * ((1 + v ^ 2) * (1 + w) * T) := by ring
          _ ≤ (1 + u ^ 2) * (1 + v) :=
            mul_le_mul_of_nonneg_left (zubLower_keyB h5).le (by linarith)
      have h3 : (1 + u ^ 2) * (1 + v) ≤
          (1 + u ^ 2) * (1 + v) * (1 + w ^ 2) * ((1 + x ^ 2) * T') := by
        calc (1 + u ^ 2) * (1 + v) = (1 + u ^ 2) * (1 + v) * 1 * 1 := by ring
          _ ≤ (1 + u ^ 2) * (1 + v) * (1 + w ^ 2) * ((1 + x ^ 2) * T') :=
            zubLower_mul4 (by linarith) (by linarith) zero_le_one zero_le_one le_rfl le_rfl
              (by linarith) hxT
      exact le_max_of_le_left (by linarith)
  · -- `n` odd or `8 ∣ n`
    left
    exact le_max_of_le_right
      (zubLower_mul4 (by linarith) (by linarith) (by linarith) (by linarith) hA3 hB2 hC2 hN2)

/-- The gap `G_10` between `(1 + u)(1 + v²)(1 + w²) T` and `(1 + u)(1 + w)`. -/
theorem tenLower_gap10 {u v w T A B C N : ℝ} (h5 : ZubLowerHyp u v w T)
    (hA : A = 1 + u ∨ A = 1 + u ^ 2 ∨ (1 ≤ A ∧ A ≤ 1 + u ^ 3))
    (hB : B = 1 + v ∨ (1 ≤ B ∧ B ≤ 1 + v ^ 2))
    (hC : C = 1 + w ∨ (1 ≤ C ∧ C ≤ 1 + w ^ 2)) (hN : 1 ≤ N ∧ N ≤ T) :
    A * B * C * N ≤ (1 + u) * (1 + v ^ 2) * (1 + w ^ 2) * T ∨
      (1 + u) * (1 + w) ≤ A * B * C * N := by
  have hu0 := h5.u0
  have hv0 := h5.v0
  have hw0 := h5.w0
  have hT1 := h5.T1
  have hu1 : u ≤ 1 := by linarith [h5.u_le]
  have hv1 : v ≤ 1 := by linarith [h5.v_le, h5.u_le]
  have hw1 : w ≤ 1 := by linarith [h5.w_le_u, h5.u_le]
  have hwv : w ≤ v := by linarith [h5.w_le_v]
  obtain ⟨hB1, hB2⟩ := zubLower_bounds hv0 hv1 hB
  obtain ⟨hC1, hC2⟩ := zubLower_bounds hw0 hw1 hC
  obtain ⟨hN1, hN2⟩ := hN
  have hv2 : (0 : ℝ) ≤ v ^ 2 := sq_nonneg v
  have hw2 : (0 : ℝ) ≤ w ^ 2 := sq_nonneg w
  rcases zubLower_weaken hu0 hu1 hA with rfl | ⟨hA1, hA2⟩
  · rcases hB with rfl | ⟨-, hB2'⟩
    · -- `2 ∥ n`, `3 ∥ n`
      right
      calc (1 + u) * (1 + w) = (1 + u) * (1 + w) * 1 * 1 := by ring
        _ ≤ (1 + u) * (1 + v) * C * N :=
          zubLower_mul4 (by linarith) (by linarith) zero_le_one zero_le_one le_rfl
            (by linarith) hC1 hN1
    · rcases hC with rfl | ⟨-, hC2'⟩
      · -- `2 ∥ n`, not `3 ∥ n`, `5 ∥ n`
        right
        calc (1 + u) * (1 + w) = (1 + u) * 1 * (1 + w) * 1 := by ring
          _ ≤ (1 + u) * B * (1 + w) * N :=
            zubLower_mul4 (by linarith) zero_le_one (by linarith) zero_le_one le_rfl hB1
              le_rfl hN1
      · -- `2 ∥ n`, not `3 ∥ n`, not `5 ∥ n`
        left
        exact zubLower_mul4 (by linarith) (by linarith) (by linarith) (by linarith)
          le_rfl hB2' hC2' hN2
  · -- not `2 ∥ n`: the value is below `1 + u`
    left
    have h1 : A * B * C * N ≤ (1 + u ^ 2) * (1 + v) * (1 + w) * T :=
      zubLower_mul4 (by linarith) (by linarith) (by linarith) (by linarith) hA2 hB2 hC2 hN2
    have h2 : 1 + u ≤ (1 + u) * (1 + v ^ 2) * (1 + w ^ 2) * T := by
      calc 1 + u = (1 + u) * 1 * 1 * 1 := by ring
        _ ≤ (1 + u) * (1 + v ^ 2) * (1 + w ^ 2) * T :=
          zubLower_mul4 (by linarith) zero_le_one zero_le_one zero_le_one le_rfl
            (by linarith) (by linarith) hT1
    linarith [zubLower_keyA h5]

/-- The gap `G_42` between `(1 + u)(1 + v)(1 + w²)(1 + x²) T'` and `(1 + u)(1 + v)(1 + x)`. -/
theorem tenLower_gap42 {u v w x T T' A B C N : ℝ} (h : NineLowerHyp u v w x T T')
    (hA : A = 1 + u ∨ A = 1 + u ^ 2 ∨ (1 ≤ A ∧ A ≤ 1 + u ^ 3))
    (hB : B = 1 + v ∨ (1 ≤ B ∧ B ≤ 1 + v ^ 2))
    (hC : C = 1 + w ∨ (1 ≤ C ∧ C ≤ 1 + w ^ 2)) (hN : 1 ≤ N ∧ N ≤ T)
    (hN' : (1 + x ≤ N ∨ N ≤ (1 + x ^ 2) * T') ∧ 1 ≤ N ∧ N ≤ (1 + x) * T') :
    A * B * C * N ≤ (1 + u) * (1 + v) * (1 + w ^ 2) * ((1 + x ^ 2) * T') ∨
      (1 + u) * (1 + v) * (1 + x) ≤ A * B * C * N := by
  have h5 := h.h6.h5
  have hu0 := h5.u0
  have hv0 := h5.v0
  have hw0 := h5.w0
  have hx0 := h.h6.x0
  have hT1 := h5.T1
  have hT1' := h.h6.T1'
  have hu1 : u ≤ 1 := by linarith [h5.u_le]
  have hv1 : v ≤ 1 := by linarith [h5.v_le, h5.u_le]
  have hw1 : w ≤ 1 := by linarith [h5.w_le_u, h5.u_le]
  have hxw : x ≤ w := by linarith [h.h6.x_le_w]
  obtain ⟨hB1, hB2⟩ := zubLower_bounds hv0 hv1 hB
  obtain ⟨hC1, hC2⟩ := zubLower_bounds hw0 hw1 hC
  obtain ⟨hN1, hN2⟩ := hN
  obtain ⟨hN'', -, -⟩ := hN'
  have hw2 : (0 : ℝ) ≤ w ^ 2 := sq_nonneg w
  have hxT : 1 ≤ (1 + x ^ 2) * T' :=
    one_le_mul_of_one_le_of_one_le (by linarith [sq_nonneg x]) hT1'
  rcases zubLower_weaken hu0 hu1 hA with rfl | ⟨hA1, hA2⟩
  · rcases hB with rfl | ⟨-, hB2'⟩
    · rcases hC with rfl | ⟨-, hC2'⟩
      · -- `2 ∥ n`, `3 ∥ n`, `5 ∥ n`
        right
        calc (1 + u) * (1 + v) * (1 + x) = (1 + u) * (1 + v) * (1 + x) * 1 := by ring
          _ ≤ (1 + u) * (1 + v) * (1 + w) * N :=
            zubLower_mul4 (by linarith) (by linarith) (by linarith) zero_le_one le_rfl le_rfl
              (by linarith) hN1
      · rcases hN'' with hN'' | hN''
        · -- `2 ∥ n`, `3 ∥ n`, not `5 ∥ n`, `7 ∥ n`
          right
          calc (1 + u) * (1 + v) * (1 + x) = (1 + u) * (1 + v) * 1 * (1 + x) := by ring
            _ ≤ (1 + u) * (1 + v) * C * N :=
              zubLower_mul4 (by linarith) (by linarith) zero_le_one (by linarith) le_rfl le_rfl
                hC1 hN''
        · -- `2 ∥ n`, `3 ∥ n`, not `5 ∥ n`, not `7 ∥ n`
          left
          exact zubLower_mul4 (by linarith) (by linarith) (by linarith) (by linarith)
            le_rfl le_rfl hC2' hN''
    · -- `2 ∥ n`, not `3 ∥ n`: the value is below `(1 + u)(1 + v)`
      left
      have h1 : (1 + u) * B * C * N ≤ (1 + u) * (1 + v ^ 2) * (1 + w) * T :=
        zubLower_mul4 (by linarith) (by linarith) (by linarith) (by linarith)
          le_rfl hB2' hC2 hN2
      have h2 : (1 + u) * (1 + v ^ 2) * (1 + w) * T ≤ (1 + u) * (1 + v) := by
        calc (1 + u) * (1 + v ^ 2) * (1 + w) * T
            = (1 + u) * ((1 + v ^ 2) * (1 + w) * T) := by ring
          _ ≤ (1 + u) * (1 + v) :=
            mul_le_mul_of_nonneg_left (zubLower_keyB h5).le (by linarith)
      have h3 : (1 + u) * (1 + v) ≤ (1 + u) * (1 + v) * (1 + w ^ 2) * ((1 + x ^ 2) * T') := by
        calc (1 + u) * (1 + v) = (1 + u) * (1 + v) * 1 * 1 := by ring
          _ ≤ (1 + u) * (1 + v) * (1 + w ^ 2) * ((1 + x ^ 2) * T') :=
            zubLower_mul4 (by linarith) (by linarith) zero_le_one zero_le_one le_rfl le_rfl
              (by linarith) hxT
      linarith
  · -- not `2 ∥ n`: the value is below `1 + u`
    left
    have h1 : A * B * C * N ≤ (1 + u ^ 2) * (1 + v) * (1 + w) * T :=
      zubLower_mul4 (by linarith) (by linarith) (by linarith) (by linarith) hA2 hB2 hC2 hN2
    have h2 : 1 + u ≤ (1 + u) * (1 + v) * (1 + w ^ 2) * ((1 + x ^ 2) * T') := by
      calc 1 + u = (1 + u) * 1 * 1 * 1 := by ring
        _ ≤ (1 + u) * (1 + v) * (1 + w ^ 2) * ((1 + x ^ 2) * T') :=
          zubLower_mul4 (by linarith) zero_le_one zero_le_one zero_le_one le_rfl
            (by linarith) (by linarith) hxT
    linarith [zubLower_keyA h5]

/-- The position of the gaps `G_84` and `G_42` relative to the six old gaps.  With `lo` and `hi`
for the two ends of a gap: `1 ≤ lo_84 < hi_84 ≤ lo_D` and `hi_B ≤ lo_42 < hi_42 ≤ lo_C`. -/
theorem nineLower_order {u v w x T T' : ℝ} (h : NineLowerHyp u v w x T T') :
    1 ≤ max ((1 + u ^ 2) * (1 + v) * (1 + w ^ 2) * ((1 + x ^ 2) * T'))
      ((1 + u ^ 3) * (1 + v) * (1 + w) * T) ∧
    max ((1 + u ^ 2) * (1 + v) * (1 + w ^ 2) * ((1 + x ^ 2) * T'))
      ((1 + u ^ 3) * (1 + v) * (1 + w) * T) < (1 + u ^ 2) * (1 + v) * (1 + x) ∧
    (1 + u ^ 2) * (1 + v) * (1 + x) ≤ (1 + u ^ 2) * (1 + v) * (1 + w ^ 2) * T ∧
    (1 + u) * (1 + v) ≤ (1 + u) * (1 + v) * (1 + w ^ 2) * ((1 + x ^ 2) * T') ∧
    (1 + u) * (1 + v) * (1 + w ^ 2) * ((1 + x ^ 2) * T') < (1 + u) * (1 + v) * (1 + x) ∧
    (1 + u) * (1 + v) * (1 + x) ≤ (1 + u) * (1 + v) * (1 + w ^ 2) * T := by
  have h5 := h.h6.h5
  have hu0 := h5.u0
  have hv0 := h5.v0
  have hw0 := h5.w0
  have hx0 := h.h6.x0
  have hT1 := h5.T1
  have hT1' := h.h6.T1'
  have hxT' := h.h6.x_le_T
  have hu2 : (0 : ℝ) ≤ u ^ 2 := sq_nonneg u
  have hw2 : (0 : ℝ) ≤ w ^ 2 := sq_nonneg w
  have hxT : 1 ≤ (1 + x ^ 2) * T' :=
    one_le_mul_of_one_le_of_one_le (by linarith [sq_nonneg x]) hT1'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `1 ≤ lo_84`
    refine le_max_of_le_left ?_
    calc (1 : ℝ) = 1 * 1 * 1 * 1 := by ring
      _ ≤ (1 + u ^ 2) * (1 + v) * (1 + w ^ 2) * ((1 + x ^ 2) * T') :=
        zubLower_mul4 zero_le_one zero_le_one zero_le_one zero_le_one (by linarith)
          (by linarith) (by linarith) hxT
  · -- `lo_84 < hi_84`
    refine max_lt ?_ ?_
    · calc (1 + u ^ 2) * (1 + v) * (1 + w ^ 2) * ((1 + x ^ 2) * T')
          = (1 + u ^ 2) * (1 + v) * ((1 + w ^ 2) * ((1 + x ^ 2) * T')) := by ring
        _ < (1 + u ^ 2) * (1 + v) * (1 + x) := mul_lt_mul_of_pos_left h.hK7 (by positivity)
    · calc (1 + u ^ 3) * (1 + v) * (1 + w) * T
          = (1 + v) * ((1 + u ^ 3) * (1 + w) * T) := by ring
        _ < (1 + v) * ((1 + u ^ 2) * (1 + x)) := mul_lt_mul_of_pos_left h.hK4 (by linarith)
        _ = (1 + u ^ 2) * (1 + v) * (1 + x) := by ring
  · -- `hi_84 ≤ lo_D`
    calc (1 + u ^ 2) * (1 + v) * (1 + x) = (1 + u ^ 2) * (1 + v) * 1 * (1 + x) := by ring
      _ ≤ (1 + u ^ 2) * (1 + v) * (1 + w ^ 2) * T :=
        zubLower_mul4 (by linarith) (by linarith) zero_le_one (by linarith) le_rfl le_rfl
          (by linarith) hxT'
  · -- `hi_B ≤ lo_42`
    calc (1 + u) * (1 + v) = (1 + u) * (1 + v) * 1 * 1 := by ring
      _ ≤ (1 + u) * (1 + v) * (1 + w ^ 2) * ((1 + x ^ 2) * T') :=
        zubLower_mul4 (by linarith) (by linarith) zero_le_one zero_le_one le_rfl le_rfl
          (by linarith) hxT
  · -- `lo_42 < hi_42`
    calc (1 + u) * (1 + v) * (1 + w ^ 2) * ((1 + x ^ 2) * T')
        = (1 + u) * (1 + v) * ((1 + w ^ 2) * ((1 + x ^ 2) * T')) := by ring
      _ < (1 + u) * (1 + v) * (1 + x) := mul_lt_mul_of_pos_left h.hK7 (by positivity)
  · -- `hi_42 ≤ lo_C`
    calc (1 + u) * (1 + v) * (1 + x) = (1 + u) * (1 + v) * 1 * (1 + x) := by ring
      _ ≤ (1 + u) * (1 + v) * (1 + w ^ 2) * T :=
        zubLower_mul4 (by linarith) (by linarith) zero_le_one (by linarith) le_rfl le_rfl
          (by linarith) hxT'

/-- The position of the gaps `G_20` and `G_10`: `1 ≤ lo_20 < hi_20 ≤ lo_84` and
`hi_A ≤ lo_10 < hi_10 ≤ lo_B`. -/
theorem tenLower_order {u v w x T T' : ℝ} (h : TenLowerHyp u v w x T T') :
    1 ≤ (1 + u ^ 2) * (1 + v ^ 2) * (1 + w ^ 2) * T ∧
    (1 + u ^ 2) * (1 + v ^ 2) * (1 + w ^ 2) * T < (1 + u ^ 2) * (1 + w) ∧
    (1 + u ^ 2) * (1 + w) ≤ max ((1 + u ^ 2) * (1 + v) * (1 + w ^ 2) * ((1 + x ^ 2) * T'))
      ((1 + u ^ 3) * (1 + v) * (1 + w) * T) ∧
    1 + u ≤ (1 + u) * (1 + v ^ 2) * (1 + w ^ 2) * T ∧
    (1 + u) * (1 + v ^ 2) * (1 + w ^ 2) * T < (1 + u) * (1 + w) ∧
    (1 + u) * (1 + w) ≤ (1 + u) * (1 + v ^ 2) * (1 + w) * T := by
  have h5 := h.h9.h6.h5
  have hu0 := h5.u0
  have hv0 := h5.v0
  have hw0 := h5.w0
  have hT1 := h5.T1
  have hT1' := h.h9.h6.T1'
  have hwv : w ≤ v := by linarith [h5.w_le_v]
  have hu2 : (0 : ℝ) ≤ u ^ 2 := sq_nonneg u
  have hv2 : (0 : ℝ) ≤ v ^ 2 := sq_nonneg v
  have hw2 : (0 : ℝ) ≤ w ^ 2 := sq_nonneg w
  have hxT : 1 ≤ (1 + x ^ 2) * T' :=
    one_le_mul_of_one_le_of_one_le (by linarith [sq_nonneg x]) hT1'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `1 ≤ lo_20`
    calc (1 : ℝ) = 1 * 1 * 1 * 1 := by ring
      _ ≤ (1 + u ^ 2) * (1 + v ^ 2) * (1 + w ^ 2) * T :=
        zubLower_mul4 zero_le_one zero_le_one zero_le_one zero_le_one (by linarith)
          (by linarith) (by linarith) hT1
  · -- `lo_20 < hi_20`
    calc (1 + u ^ 2) * (1 + v ^ 2) * (1 + w ^ 2) * T
        = (1 + u ^ 2) * ((1 + v ^ 2) * (1 + w ^ 2) * T) := by ring
      _ < (1 + u ^ 2) * (1 + w) := mul_lt_mul_of_pos_left h.hS (by linarith)
  · -- `hi_20 ≤ lo_84`
    refine le_max_of_le_left ?_
    calc (1 + u ^ 2) * (1 + w) = (1 + u ^ 2) * (1 + w) * 1 * 1 := by ring
      _ ≤ (1 + u ^ 2) * (1 + v) * (1 + w ^ 2) * ((1 + x ^ 2) * T') :=
        zubLower_mul4 (by linarith) (by linarith) zero_le_one zero_le_one le_rfl (by linarith)
          (by linarith) hxT
  · -- `hi_A ≤ lo_10`
    calc 1 + u = (1 + u) * 1 * 1 * 1 := by ring
      _ ≤ (1 + u) * (1 + v ^ 2) * (1 + w ^ 2) * T :=
        zubLower_mul4 (by linarith) zero_le_one zero_le_one zero_le_one le_rfl (by linarith)
          (by linarith) hT1
  · -- `lo_10 < hi_10`
    calc (1 + u) * (1 + v ^ 2) * (1 + w ^ 2) * T
        = (1 + u) * ((1 + v ^ 2) * (1 + w ^ 2) * T) := by ring
      _ < (1 + u) * (1 + w) := mul_lt_mul_of_pos_left h.hS (by linarith)
  · -- `hi_10 ≤ lo_B`
    calc (1 + u) * (1 + w) = (1 + u) * 1 * (1 + w) * 1 := by ring
      _ ≤ (1 + u) * (1 + v ^ 2) * (1 + w) * T :=
        zubLower_mul4 (by linarith) zero_le_one (by linarith) zero_le_one le_rfl (by linarith)
          le_rfl hT1

/-! ### Chains of separated points -/

/-- If `x 0 < g 0 < x 1 < g 1 < ⋯ < g (n - 1) < x n`, where the points `x i` lie in `K` and the
points `g i` do not, then `K` has at least `n + 1` connected components. -/
theorem tenLower_chain {K : Set ℝ} {n : ℕ} (x : Fin (n + 1) → ℝ) (g : Fin n → ℝ)
    (hx : ∀ i, x i ∈ K) (hg : ∀ i, g i ∉ K)
    (h1 : ∀ i : Fin n, x i.castSucc < g i) (h2 : ∀ i : Fin n, g i < x i.succ) :
    ((n + 1 : ℕ) : ℕ∞) ≤ numComponents K := by
  have hmono : StrictMono x := Fin.strictMono_iff_lt_succ.mpr fun i => (h1 i).trans (h2 i)
  refine le_numComponents_of_separated x hx fun i j hij => ?_
  have hij' : i.val < j.val := hij
  have hi : i.val < n := by
    have := j.isLt
    omega
  have e : (⟨i.val, hi⟩ : Fin n).castSucc = i := Fin.ext rfl
  refine ⟨g ⟨i.val, hi⟩, hg _, ?_, ?_⟩
  · have h3 := h1 ⟨i.val, hi⟩
    rwa [e] at h3
  · have h3 := h2 ⟨i.val, hi⟩
    have h4 : (⟨i.val, hi⟩ : Fin n).succ ≤ j := by
      rw [Fin.le_def]
      show i.val + 1 ≤ j.val
      omega
    exact lt_of_lt_of_le h3 (hmono.monotone h4)

/-- Nine points of `K` separated by eight points outside `K`: at least nine components. -/
theorem tenLower_nine_le_numComponents {K : Set ℝ}
    {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ g₁ g₂ g₃ g₄ g₅ g₆ g₇ g₈ : ℝ}
    (hx₀ : x₀ ∈ K) (hx₁ : x₁ ∈ K) (hx₂ : x₂ ∈ K) (hx₃ : x₃ ∈ K) (hx₄ : x₄ ∈ K) (hx₅ : x₅ ∈ K)
    (hx₆ : x₆ ∈ K) (hx₇ : x₇ ∈ K) (hx₈ : x₈ ∈ K)
    (hg₁ : g₁ ∉ K) (hg₂ : g₂ ∉ K) (hg₃ : g₃ ∉ K) (hg₄ : g₄ ∉ K) (hg₅ : g₅ ∉ K) (hg₆ : g₆ ∉ K)
    (hg₇ : g₇ ∉ K) (hg₈ : g₈ ∉ K)
    (h₁ : x₀ < g₁) (h₁' : g₁ < x₁) (h₂ : x₁ < g₂) (h₂' : g₂ < x₂) (h₃ : x₂ < g₃)
    (h₃' : g₃ < x₃) (h₄ : x₃ < g₄) (h₄' : g₄ < x₄) (h₅ : x₄ < g₅) (h₅' : g₅ < x₅)
    (h₆ : x₅ < g₆) (h₆' : g₆ < x₆) (h₇ : x₆ < g₇) (h₇' : g₇ < x₇) (h₈ : x₇ < g₈)
    (h₈' : g₈ < x₈) : 9 ≤ numComponents K := by
  have h := tenLower_chain (K := K) (n := 8) ![x₀, x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈]
    ![g₁, g₂, g₃, g₄, g₅, g₆, g₇, g₈] ?_ ?_ ?_ ?_
  · exact_mod_cast h
  · intro i
    fin_cases i
    · exact hx₀
    · exact hx₁
    · exact hx₂
    · exact hx₃
    · exact hx₄
    · exact hx₅
    · exact hx₆
    · exact hx₇
    · exact hx₈
  · intro i
    fin_cases i
    · exact hg₁
    · exact hg₂
    · exact hg₃
    · exact hg₄
    · exact hg₅
    · exact hg₆
    · exact hg₇
    · exact hg₈
  · intro i
    fin_cases i
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
    · exact h₅
    · exact h₆
    · exact h₇
    · exact h₈
  · intro i
    fin_cases i
    · exact h₁'
    · exact h₂'
    · exact h₃'
    · exact h₄'
    · exact h₅'
    · exact h₆'
    · exact h₇'
    · exact h₈'

/-- Eleven points of `K` separated by ten points outside `K`: at least eleven components. -/
theorem tenLower_eleven_le_numComponents {K : Set ℝ}
    {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ g₁ g₂ g₃ g₄ g₅ g₆ g₇ g₈ g₉ g₁₀ : ℝ}
    (hx₀ : x₀ ∈ K) (hx₁ : x₁ ∈ K) (hx₂ : x₂ ∈ K) (hx₃ : x₃ ∈ K) (hx₄ : x₄ ∈ K) (hx₅ : x₅ ∈ K)
    (hx₆ : x₆ ∈ K) (hx₇ : x₇ ∈ K) (hx₈ : x₈ ∈ K) (hx₉ : x₉ ∈ K) (hx₁₀ : x₁₀ ∈ K)
    (hg₁ : g₁ ∉ K) (hg₂ : g₂ ∉ K) (hg₃ : g₃ ∉ K) (hg₄ : g₄ ∉ K) (hg₅ : g₅ ∉ K) (hg₆ : g₆ ∉ K)
    (hg₇ : g₇ ∉ K) (hg₈ : g₈ ∉ K) (hg₉ : g₉ ∉ K) (hg₁₀ : g₁₀ ∉ K)
    (h₁ : x₀ < g₁) (h₁' : g₁ < x₁) (h₂ : x₁ < g₂) (h₂' : g₂ < x₂) (h₃ : x₂ < g₃)
    (h₃' : g₃ < x₃) (h₄ : x₃ < g₄) (h₄' : g₄ < x₄) (h₅ : x₄ < g₅) (h₅' : g₅ < x₅)
    (h₆ : x₅ < g₆) (h₆' : g₆ < x₆) (h₇ : x₆ < g₇) (h₇' : g₇ < x₇) (h₈ : x₇ < g₈)
    (h₈' : g₈ < x₈) (h₉ : x₈ < g₉) (h₉' : g₉ < x₉) (h₁₀ : x₉ < g₁₀) (h₁₀' : g₁₀ < x₁₀) :
    11 ≤ numComponents K := by
  have h := tenLower_chain (K := K) (n := 10) ![x₀, x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉, x₁₀]
    ![g₁, g₂, g₃, g₄, g₅, g₆, g₇, g₈, g₉, g₁₀] ?_ ?_ ?_ ?_
  · exact_mod_cast h
  · intro i
    fin_cases i
    · exact hx₀
    · exact hx₁
    · exact hx₂
    · exact hx₃
    · exact hx₄
    · exact hx₅
    · exact hx₆
    · exact hx₇
    · exact hx₈
    · exact hx₉
    · exact hx₁₀
  · intro i
    fin_cases i
    · exact hg₁
    · exact hg₂
    · exact hg₃
    · exact hg₄
    · exact hg₅
    · exact hg₆
    · exact hg₇
    · exact hg₈
    · exact hg₉
    · exact hg₁₀
  · intro i
    fin_cases i
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
    · exact h₅
    · exact h₆
    · exact h₇
    · exact h₈
    · exact h₉
    · exact h₁₀
  · intro i
    fin_cases i
    · exact h₁'
    · exact h₂'
    · exact h₃'
    · exact h₄'
    · exact h₅'
    · exact h₆'
    · exact h₇'
    · exact h₈'
    · exact h₉'
    · exact h₁₀'

/-! ### The abstract form of the lower bounds -/

/-- Every value is `A * B * C * N`, where `A`, `B`, `C` are the local factors at `2`, `3`, `5`
and `N = D * M` is the value at the 5-rough part. -/
theorem tenLower_key {f : ℕ → ℝ} {u v w x T T' : ℝ} (h6 : SixLowerHyp u v w x T T')
    (key : ∀ n : ℕ, 0 < n → ∃ A B C D M : ℝ, f n = A * B * C * (D * M) ∧
      (A = 1 + u ∨ A = 1 + u ^ 2 ∨ (1 ≤ A ∧ A ≤ 1 + u ^ 3)) ∧
      (B = 1 + v ∨ (1 ≤ B ∧ B ≤ 1 + v ^ 2)) ∧
      (C = 1 + w ∨ (1 ≤ C ∧ C ≤ 1 + w ^ 2)) ∧
      (D = 1 + x ∨ (1 ≤ D ∧ D ≤ 1 + x ^ 2)) ∧ (1 ≤ M ∧ M ≤ T') ∧ D * M ≤ T) :
    ∀ n : ℕ, 0 < n → ∃ A B C N : ℝ, f n = A * B * C * N ∧
      (A = 1 + u ∨ A = 1 + u ^ 2 ∨ (1 ≤ A ∧ A ≤ 1 + u ^ 3)) ∧
      (B = 1 + v ∨ (1 ≤ B ∧ B ≤ 1 + v ^ 2)) ∧
      (C = 1 + w ∨ (1 ≤ C ∧ C ≤ 1 + w ^ 2)) ∧ (1 ≤ N ∧ N ≤ T) ∧
      ((1 + x ≤ N ∨ N ≤ (1 + x ^ 2) * T') ∧ 1 ≤ N ∧ N ≤ (1 + x) * T') := by
  have h5 := h6.h5
  have hx1 : x ≤ 1 := by linarith [h6.x_le_u, h5.u_le, h5.u0]
  intro n hn
  obtain ⟨A, B, C, D, M, hfn, hA, hB, hC, hD, hM, hDM⟩ := key n hn
  have hN := sixLower_rough h6.x0 hx1 hD hM
  exact ⟨A, B, C, D * M, hfn, hA, hB, hC, ⟨hN.2.1, hDM⟩, hN⟩

/-- The eight intervals `G_84`, `G_D`, `G_F`, `G_A`, `G_B`, `G_42`, `G_C`, `G_E` contain no value
of `f`. -/
theorem nineLower_gaps {f : ℕ → ℝ} {u v w x T T' : ℝ} (h : NineLowerHyp u v w x T T')
    (key : ∀ n : ℕ, 0 < n → ∃ A B C N : ℝ, f n = A * B * C * N ∧
      (A = 1 + u ∨ A = 1 + u ^ 2 ∨ (1 ≤ A ∧ A ≤ 1 + u ^ 3)) ∧
      (B = 1 + v ∨ (1 ≤ B ∧ B ≤ 1 + v ^ 2)) ∧
      (C = 1 + w ∨ (1 ≤ C ∧ C ≤ 1 + w ^ 2)) ∧ (1 ≤ N ∧ N ≤ T) ∧
      ((1 + x ≤ N ∨ N ≤ (1 + x ^ 2) * T') ∧ 1 ≤ N ∧ N ≤ (1 + x) * T')) :
    (∀ n : ℕ, 0 < n →
      f n ≤ max ((1 + u ^ 2) * (1 + v) * (1 + w ^ 2) * ((1 + x ^ 2) * T'))
        ((1 + u ^ 3) * (1 + v) * (1 + w) * T) ∨
      (1 + u ^ 2) * (1 + v) * (1 + x) ≤ f n) ∧
    (∀ n : ℕ, 0 < n → f n ≤ (1 + u ^ 2) * (1 + v) * (1 + w ^ 2) * T ∨
      (1 + u ^ 2) * (1 + v) * (1 + w) ≤ f n) ∧
    (∀ n : ℕ, 0 < n → f n ≤ (1 + u ^ 2) * (1 + v) * (1 + w) * ((1 + x ^ 2) * T') ∨
      (1 + u ^ 2) * (1 + v) * (1 + w) * (1 + x) ≤ f n) ∧
    (∀ n : ℕ, 0 < n → f n ≤ (1 + u ^ 2) * (1 + v) * (1 + w) * T ∨ 1 + u ≤ f n) ∧
    (∀ n : ℕ, 0 < n → f n ≤ (1 + u) * (1 + v ^ 2) * (1 + w) * T ∨ (1 + u) * (1 + v) ≤ f n) ∧
    (∀ n : ℕ, 0 < n → f n ≤ (1 + u) * (1 + v) * (1 + w ^ 2) * ((1 + x ^ 2) * T') ∨
      (1 + u) * (1 + v) * (1 + x) ≤ f n) ∧
    (∀ n : ℕ, 0 < n → f n ≤ (1 + u) * (1 + v) * (1 + w ^ 2) * T ∨
      (1 + u) * (1 + v) * (1 + w) ≤ f n) ∧
    (∀ n : ℕ, 0 < n → f n ≤ (1 + u) * (1 + v) * (1 + w) * ((1 + x ^ 2) * T') ∨
      (1 + u) * (1 + v) * (1 + w) * (1 + x) ≤ f n) := by
  have h6 := h.h6
  have h5 := h6.h5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨A, B, C, N, hfn, hA, hB, hC, hN, hN'⟩ := key n hn
    rw [hfn]
    exact tenLower_gap84 h hA hB hC hN hN'
  · intro n hn
    obtain ⟨A, B, C, N, hfn, hA, hB, hC, hN, -⟩ := key n hn
    rw [hfn]
    exact zubLower_gapD h5 hA hB hC hN
  · intro n hn
    obtain ⟨A, B, C, N, hfn, hA, hB, hC, -, hN⟩ := key n hn
    rw [hfn]
    exact sixLower_gapF h6 hA hB hC hN
  · intro n hn
    obtain ⟨A, B, C, N, hfn, hA, hB, hC, hN, -⟩ := key n hn
    rw [hfn]
    exact zubLower_gapA h5 hA hB hC hN
  · intro n hn
    obtain ⟨A, B, C, N, hfn, hA, hB, hC, hN, -⟩ := key n hn
    rw [hfn]
    exact zubLower_gapB h5 hA hB hC hN
  · intro n hn
    obtain ⟨A, B, C, N, hfn, hA, hB, hC, hN, hN'⟩ := key n hn
    rw [hfn]
    exact tenLower_gap42 h hA hB hC hN hN'
  · intro n hn
    obtain ⟨A, B, C, N, hfn, hA, hB, hC, hN, -⟩ := key n hn
    rw [hfn]
    exact zubLower_gapC h5 hA hB hC hN
  · intro n hn
    obtain ⟨A, B, C, N, hfn, hA, hB, hC, -, hN⟩ := key n hn
    rw [hfn]
    exact sixLower_gapE h6 hA hB hC hN

/-- The abstract form of the lower bound `9`: the nine values
`f 1 < f 84 < f 60 < f 420 < f 2 < f 6 < f 42 < f 30 < f 210` are separated by the midpoints of
the eight gaps `G_84`, `G_D`, `G_F`, `G_A`, `G_B`, `G_42`, `G_C`, `G_E`. -/
theorem nineLower_final {f : ℕ → ℝ} {u v w x T T' : ℝ} (h : NineLowerHyp u v w x T T')
    (hf1 : f 1 = 1) (hf2 : f 2 = 1 + u) (hf6 : f 6 = (1 + u) * (1 + v))
    (hf30 : f 30 = (1 + u) * (1 + v) * (1 + w))
    (hf42 : f 42 = (1 + u) * (1 + v) * (1 + x))
    (hf60 : f 60 = (1 + u ^ 2) * (1 + v) * (1 + w))
    (hf84 : f 84 = (1 + u ^ 2) * (1 + v) * (1 + x))
    (hf210 : f 210 = (1 + u) * (1 + v) * (1 + w) * (1 + x))
    (hf420 : f 420 = (1 + u ^ 2) * (1 + v) * (1 + w) * (1 + x))
    (key : ∀ n : ℕ, 0 < n → ∃ A B C D M : ℝ, f n = A * B * C * (D * M) ∧
      (A = 1 + u ∨ A = 1 + u ^ 2 ∨ (1 ≤ A ∧ A ≤ 1 + u ^ 3)) ∧
      (B = 1 + v ∨ (1 ≤ B ∧ B ≤ 1 + v ^ 2)) ∧
      (C = 1 + w ∨ (1 ≤ C ∧ C ≤ 1 + w ^ 2)) ∧
      (D = 1 + x ∨ (1 ≤ D ∧ D ≤ 1 + x ^ 2)) ∧ (1 ≤ M ∧ M ≤ T') ∧ D * M ≤ T) :
    9 ≤ numComponents (closure (posRange f)) := by
  have h6 := h.h6
  have h5 := h6.h5
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩ := zubLower_order h5
  obtain ⟨p1, p2, p3, p4, p5⟩ := sixLower_order h6
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := nineLower_order h
  obtain ⟨g84, gD, gF, gA, gB, g42, gC, gE⟩ := nineLower_gaps h (tenLower_key h6 key)
  refine tenLower_nine_le_numComponents
    (mem_closure_posRange (f := f) (n := 1) one_pos)
    (mem_closure_posRange (f := f) (n := 84) (by norm_num))
    (mem_closure_posRange (f := f) (n := 60) (by norm_num))
    (mem_closure_posRange (f := f) (n := 420) (by norm_num))
    (mem_closure_posRange (f := f) (n := 2) (by norm_num))
    (mem_closure_posRange (f := f) (n := 6) (by norm_num))
    (mem_closure_posRange (f := f) (n := 42) (by norm_num))
    (mem_closure_posRange (f := f) (n := 30) (by norm_num))
    (mem_closure_posRange (f := f) (n := 210) (by norm_num))
    (not_mem_closure_posRange_of_gap
      (g := (max ((1 + u ^ 2) * (1 + v) * (1 + w ^ 2) * ((1 + x ^ 2) * T'))
        ((1 + u ^ 3) * (1 + v) * (1 + w) * T) + (1 + u ^ 2) * (1 + v) * (1 + x)) / 2)
      ?_ ?_ g84)
    (not_mem_closure_posRange_of_gap
      (g := ((1 + u ^ 2) * (1 + v) * (1 + w ^ 2) * T + (1 + u ^ 2) * (1 + v) * (1 + w)) / 2)
      ?_ ?_ gD)
    (not_mem_closure_posRange_of_gap
      (g := ((1 + u ^ 2) * (1 + v) * (1 + w) * ((1 + x ^ 2) * T') +
        (1 + u ^ 2) * (1 + v) * (1 + w) * (1 + x)) / 2) ?_ ?_ gF)
    (not_mem_closure_posRange_of_gap
      (g := ((1 + u ^ 2) * (1 + v) * (1 + w) * T + (1 + u)) / 2) ?_ ?_ gA)
    (not_mem_closure_posRange_of_gap
      (g := ((1 + u) * (1 + v ^ 2) * (1 + w) * T + (1 + u) * (1 + v)) / 2) ?_ ?_ gB)
    (not_mem_closure_posRange_of_gap
      (g := ((1 + u) * (1 + v) * (1 + w ^ 2) * ((1 + x ^ 2) * T') +
        (1 + u) * (1 + v) * (1 + x)) / 2) ?_ ?_ g42)
    (not_mem_closure_posRange_of_gap
      (g := ((1 + u) * (1 + v) * (1 + w ^ 2) * T + (1 + u) * (1 + v) * (1 + w)) / 2)
      ?_ ?_ gC)
    (not_mem_closure_posRange_of_gap
      (g := ((1 + u) * (1 + v) * (1 + w) * ((1 + x ^ 2) * T') +
        (1 + u) * (1 + v) * (1 + w) * (1 + x)) / 2) ?_ ?_ gE)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals linarith

/-- The abstract form of the lower bound `11`: the eleven values
`f 1 < f 20 < f 84 < f 60 < f 420 < f 2 < f 10 < f 6 < f 42 < f 30 < f 210` are separated by the
midpoints of the ten gaps `G_20`, `G_84`, `G_D`, `G_F`, `G_A`, `G_10`, `G_B`, `G_42`, `G_C`,
`G_E`. -/
theorem tenLower_final {f : ℕ → ℝ} {u v w x T T' : ℝ} (h : TenLowerHyp u v w x T T')
    (hf1 : f 1 = 1) (hf2 : f 2 = 1 + u) (hf6 : f 6 = (1 + u) * (1 + v))
    (hf10 : f 10 = (1 + u) * (1 + w)) (hf20 : f 20 = (1 + u ^ 2) * (1 + w))
    (hf30 : f 30 = (1 + u) * (1 + v) * (1 + w))
    (hf42 : f 42 = (1 + u) * (1 + v) * (1 + x))
    (hf60 : f 60 = (1 + u ^ 2) * (1 + v) * (1 + w))
    (hf84 : f 84 = (1 + u ^ 2) * (1 + v) * (1 + x))
    (hf210 : f 210 = (1 + u) * (1 + v) * (1 + w) * (1 + x))
    (hf420 : f 420 = (1 + u ^ 2) * (1 + v) * (1 + w) * (1 + x))
    (key : ∀ n : ℕ, 0 < n → ∃ A B C D M : ℝ, f n = A * B * C * (D * M) ∧
      (A = 1 + u ∨ A = 1 + u ^ 2 ∨ (1 ≤ A ∧ A ≤ 1 + u ^ 3)) ∧
      (B = 1 + v ∨ (1 ≤ B ∧ B ≤ 1 + v ^ 2)) ∧
      (C = 1 + w ∨ (1 ≤ C ∧ C ≤ 1 + w ^ 2)) ∧
      (D = 1 + x ∨ (1 ≤ D ∧ D ≤ 1 + x ^ 2)) ∧ (1 ≤ M ∧ M ≤ T') ∧ D * M ≤ T) :
    11 ≤ numComponents (closure (posRange f)) := by
  have h9 := h.h9
  have h6 := h9.h6
  have h5 := h6.h5
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩ := zubLower_order h5
  obtain ⟨p1, p2, p3, p4, p5⟩ := sixLower_order h6
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := nineLower_order h9
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := tenLower_order h
  have key' := tenLower_key h6 key
  obtain ⟨g84, gD, gF, gA, gB, g42, gC, gE⟩ := nineLower_gaps h9 key'
  have g20 : ∀ n : ℕ, 0 < n → f n ≤ (1 + u ^ 2) * (1 + v ^ 2) * (1 + w ^ 2) * T ∨
      (1 + u ^ 2) * (1 + w) ≤ f n := by
    intro n hn
    obtain ⟨A, B, C, N, hfn, hA, hB, hC, hN, -⟩ := key' n hn
    rw [hfn]
    exact tenLower_gap20 h5 h.uu_le_v hA hB hC hN
  have g10 : ∀ n : ℕ, 0 < n → f n ≤ (1 + u) * (1 + v ^ 2) * (1 + w ^ 2) * T ∨
      (1 + u) * (1 + w) ≤ f n := by
    intro n hn
    obtain ⟨A, B, C, N, hfn, hA, hB, hC, hN, -⟩ := key' n hn
    rw [hfn]
    exact tenLower_gap10 h5 hA hB hC hN
  refine tenLower_eleven_le_numComponents
    (mem_closure_posRange (f := f) (n := 1) one_pos)
    (mem_closure_posRange (f := f) (n := 20) (by norm_num))
    (mem_closure_posRange (f := f) (n := 84) (by norm_num))
    (mem_closure_posRange (f := f) (n := 60) (by norm_num))
    (mem_closure_posRange (f := f) (n := 420) (by norm_num))
    (mem_closure_posRange (f := f) (n := 2) (by norm_num))
    (mem_closure_posRange (f := f) (n := 10) (by norm_num))
    (mem_closure_posRange (f := f) (n := 6) (by norm_num))
    (mem_closure_posRange (f := f) (n := 42) (by norm_num))
    (mem_closure_posRange (f := f) (n := 30) (by norm_num))
    (mem_closure_posRange (f := f) (n := 210) (by norm_num))
    (not_mem_closure_posRange_of_gap
      (g := ((1 + u ^ 2) * (1 + v ^ 2) * (1 + w ^ 2) * T + (1 + u ^ 2) * (1 + w)) / 2)
      ?_ ?_ g20)
    (not_mem_closure_posRange_of_gap
      (g := (max ((1 + u ^ 2) * (1 + v) * (1 + w ^ 2) * ((1 + x ^ 2) * T'))
        ((1 + u ^ 3) * (1 + v) * (1 + w) * T) + (1 + u ^ 2) * (1 + v) * (1 + x)) / 2)
      ?_ ?_ g84)
    (not_mem_closure_posRange_of_gap
      (g := ((1 + u ^ 2) * (1 + v) * (1 + w ^ 2) * T + (1 + u ^ 2) * (1 + v) * (1 + w)) / 2)
      ?_ ?_ gD)
    (not_mem_closure_posRange_of_gap
      (g := ((1 + u ^ 2) * (1 + v) * (1 + w) * ((1 + x ^ 2) * T') +
        (1 + u ^ 2) * (1 + v) * (1 + w) * (1 + x)) / 2) ?_ ?_ gF)
    (not_mem_closure_posRange_of_gap
      (g := ((1 + u ^ 2) * (1 + v) * (1 + w) * T + (1 + u)) / 2) ?_ ?_ gA)
    (not_mem_closure_posRange_of_gap
      (g := ((1 + u) * (1 + v ^ 2) * (1 + w ^ 2) * T + (1 + u) * (1 + w)) / 2) ?_ ?_ g10)
    (not_mem_closure_posRange_of_gap
      (g := ((1 + u) * (1 + v ^ 2) * (1 + w) * T + (1 + u) * (1 + v)) / 2) ?_ ?_ gB)
    (not_mem_closure_posRange_of_gap
      (g := ((1 + u) * (1 + v) * (1 + w ^ 2) * ((1 + x ^ 2) * T') +
        (1 + u) * (1 + v) * (1 + x)) / 2) ?_ ?_ g42)
    (not_mem_closure_posRange_of_gap
      (g := ((1 + u) * (1 + v) * (1 + w ^ 2) * T + (1 + u) * (1 + v) * (1 + w)) / 2)
      ?_ ?_ gC)
    (not_mem_closure_posRange_of_gap
      (g := ((1 + u) * (1 + v) * (1 + w) * ((1 + x ^ 2) * T') +
        (1 + u) * (1 + v) * (1 + w) * (1 + x)) / 2) ?_ ?_ gE)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals linarith

/-! ### The unitary divisor function -/

/-- The values of `σ*_{-r}` at the eleven integers `1, 2, 6, 10, 20, 30, 42, 60, 84, 210, 420`. -/
theorem tenLower_values (r : ℝ) :
    unitarySigma (-r) 1 = 1 ∧
    unitarySigma (-r) 2 = 1 + (2 : ℝ) ^ (-r) ∧
    unitarySigma (-r) 6 = (1 + (2 : ℝ) ^ (-r)) * (1 + (3 : ℝ) ^ (-r)) ∧
    unitarySigma (-r) 10 = (1 + (2 : ℝ) ^ (-r)) * (1 + (5 : ℝ) ^ (-r)) ∧
    unitarySigma (-r) 20 = (1 + ((2 : ℝ) ^ (-r)) ^ 2) * (1 + (5 : ℝ) ^ (-r)) ∧
    unitarySigma (-r) 30 = (1 + (2 : ℝ) ^ (-r)) * (1 + (3 : ℝ) ^ (-r)) * (1 + (5 : ℝ) ^ (-r)) ∧
    unitarySigma (-r) 42 = (1 + (2 : ℝ) ^ (-r)) * (1 + (3 : ℝ) ^ (-r)) * (1 + (7 : ℝ) ^ (-r)) ∧
    unitarySigma (-r) 60 =
      (1 + ((2 : ℝ) ^ (-r)) ^ 2) * (1 + (3 : ℝ) ^ (-r)) * (1 + (5 : ℝ) ^ (-r)) ∧
    unitarySigma (-r) 84 =
      (1 + ((2 : ℝ) ^ (-r)) ^ 2) * (1 + (3 : ℝ) ^ (-r)) * (1 + (7 : ℝ) ^ (-r)) ∧
    unitarySigma (-r) 210 =
      (1 + (2 : ℝ) ^ (-r)) * (1 + (3 : ℝ) ^ (-r)) * (1 + (5 : ℝ) ^ (-r)) *
        (1 + (7 : ℝ) ^ (-r)) ∧
    unitarySigma (-r) 420 =
      (1 + ((2 : ℝ) ^ (-r)) ^ 2) * (1 + (3 : ℝ) ^ (-r)) * (1 + (5 : ℝ) ^ (-r)) *
        (1 + (7 : ℝ) ^ (-r)) := by
  have hmul := unitarySigma_isMul (-r)
  have h7p : Nat.Prime 7 := by norm_num
  have e2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  have e3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
  have e5 : ((5 : ℕ) : ℝ) = 5 := by norm_num
  have e7 : ((7 : ℕ) : ℝ) = 7 := by norm_num
  have hf1 : unitarySigma (-r) 1 = 1 := hmul.map_one
  have hf2 : unitarySigma (-r) 2 = 1 + (2 : ℝ) ^ (-r) := by
    rw [usig_prime r Nat.prime_two, e2]
  have hf3 : unitarySigma (-r) 3 = 1 + (3 : ℝ) ^ (-r) := by
    rw [usig_prime r Nat.prime_three, e3]
  have hf5 : unitarySigma (-r) 5 = 1 + (5 : ℝ) ^ (-r) := by
    rw [usig_prime r Nat.prime_five, e5]
  have hf7 : unitarySigma (-r) 7 = 1 + (7 : ℝ) ^ (-r) := by
    rw [usig_prime r h7p, e7]
  have hf4 : unitarySigma (-r) (2 ^ 2) = 1 + ((2 : ℝ) ^ (-r)) ^ 2 := by
    rw [usig_prime_pow r Nat.prime_two two_pos, e2]
  have hf6 : unitarySigma (-r) 6 = (1 + (2 : ℝ) ^ (-r)) * (1 + (3 : ℝ) ^ (-r)) := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, hmul.map_mul 2 3 (by norm_num), hf2, hf3]
  have hf10 : unitarySigma (-r) 10 = (1 + (2 : ℝ) ^ (-r)) * (1 + (5 : ℝ) ^ (-r)) := by
    rw [show (10 : ℕ) = 2 * 5 by norm_num, hmul.map_mul 2 5 (by norm_num), hf2, hf5]
  have hf20 : unitarySigma (-r) 20 = (1 + ((2 : ℝ) ^ (-r)) ^ 2) * (1 + (5 : ℝ) ^ (-r)) := by
    rw [show (20 : ℕ) = 2 ^ 2 * 5 by norm_num, hmul.map_mul (2 ^ 2) 5 (by norm_num), hf4, hf5]
  have hf30 : unitarySigma (-r) 30 =
      (1 + (2 : ℝ) ^ (-r)) * (1 + (3 : ℝ) ^ (-r)) * (1 + (5 : ℝ) ^ (-r)) := by
    rw [show (30 : ℕ) = 2 * 3 * 5 by norm_num, hmul.map_mul (2 * 3) 5 (by norm_num),
      hmul.map_mul 2 3 (by norm_num), hf2, hf3, hf5]
  have hf42 : unitarySigma (-r) 42 =
      (1 + (2 : ℝ) ^ (-r)) * (1 + (3 : ℝ) ^ (-r)) * (1 + (7 : ℝ) ^ (-r)) := by
    rw [show (42 : ℕ) = 6 * 7 by norm_num, hmul.map_mul 6 7 (by norm_num), hf6, hf7]
  have hf60 : unitarySigma (-r) 60 =
      (1 + ((2 : ℝ) ^ (-r)) ^ 2) * (1 + (3 : ℝ) ^ (-r)) * (1 + (5 : ℝ) ^ (-r)) := by
    rw [show (60 : ℕ) = 2 ^ 2 * 3 * 5 by norm_num, hmul.map_mul (2 ^ 2 * 3) 5 (by norm_num),
      hmul.map_mul (2 ^ 2) 3 (by norm_num), hf4, hf3, hf5]
  have hf84 : unitarySigma (-r) 84 =
      (1 + ((2 : ℝ) ^ (-r)) ^ 2) * (1 + (3 : ℝ) ^ (-r)) * (1 + (7 : ℝ) ^ (-r)) := by
    rw [show (84 : ℕ) = 2 ^ 2 * 3 * 7 by norm_num, hmul.map_mul (2 ^ 2 * 3) 7 (by norm_num),
      hmul.map_mul (2 ^ 2) 3 (by norm_num), hf4, hf3, hf7]
  have hf210 : unitarySigma (-r) 210 =
      (1 + (2 : ℝ) ^ (-r)) * (1 + (3 : ℝ) ^ (-r)) * (1 + (5 : ℝ) ^ (-r)) *
        (1 + (7 : ℝ) ^ (-r)) := by
    rw [show (210 : ℕ) = 30 * 7 by norm_num, hmul.map_mul 30 7 (by norm_num), hf30, hf7]
  have hf420 : unitarySigma (-r) 420 =
      (1 + ((2 : ℝ) ^ (-r)) ^ 2) * (1 + (3 : ℝ) ^ (-r)) * (1 + (5 : ℝ) ^ (-r)) *
        (1 + (7 : ℝ) ^ (-r)) := by
    rw [show (420 : ℕ) = 60 * 7 by norm_num, hmul.map_mul 60 7 (by norm_num), hf60, hf7]
  exact ⟨hf1, hf2, hf6, hf10, hf20, hf30, hf42, hf60, hf84, hf210, hf420⟩

/-- The factorization of an arbitrary value of `σ*_{-r}` into the local factors at `2`, `3`, `5`
and `7` and the value at the 7-rough part. -/
theorem tenLower_factor {r : ℝ} (hr : 1 < r) :
    ∀ n : ℕ, 0 < n → ∃ A B C D M : ℝ, unitarySigma (-r) n = A * B * C * (D * M) ∧
      (A = 1 + (2 : ℝ) ^ (-r) ∨ A = 1 + ((2 : ℝ) ^ (-r)) ^ 2 ∨
        (1 ≤ A ∧ A ≤ 1 + ((2 : ℝ) ^ (-r)) ^ 3)) ∧
      (B = 1 + (3 : ℝ) ^ (-r) ∨ (1 ≤ B ∧ B ≤ 1 + ((3 : ℝ) ^ (-r)) ^ 2)) ∧
      (C = 1 + (5 : ℝ) ^ (-r) ∨ (1 ≤ C ∧ C ≤ 1 + ((5 : ℝ) ^ (-r)) ^ 2)) ∧
      (D = 1 + (7 : ℝ) ^ (-r) ∨ (1 ≤ D ∧ D ≤ 1 + ((7 : ℝ) ^ (-r)) ^ 2)) ∧
      (1 ≤ M ∧ M ≤ tail (unitarySigma (-r)) 7) ∧ D * M ≤ tail (unitarySigma (-r)) 5 := by
  have hr0 : 0 < r := by linarith
  have hmul := unitarySigma_isMul (-r)
  have hb := usig_bdd hr
  have h7p : Nat.Prime 7 := by norm_num
  have e2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  have e3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
  have e5 : ((5 : ℕ) : ℝ) = 5 := by norm_num
  have e7 : ((7 : ℕ) : ℝ) = 7 := by norm_num
  intro n hn
  obtain ⟨a, b, c, d, m, hm5, hm7, hfm, hfn⟩ := sixLower_decomp r hn
  refine ⟨_, _, _, _, _, hfn, ?_, ?_, ?_, ?_, ⟨hmul.one_le m hm7.1, le_tail hb hm7⟩, ?_⟩
  · have h := zubLower_local hr0 Nat.prime_two a
    rwa [e2] at h
  · have h := zubLower_weaken (uc_pos r Nat.prime_three) (uc_lt_one hr0 Nat.prime_three).le
      (zubLower_local hr0 Nat.prime_three b)
    rwa [e3] at h
  · have h := zubLower_weaken (uc_pos r Nat.prime_five) (uc_lt_one hr0 Nat.prime_five).le
      (zubLower_local hr0 Nat.prime_five c)
    rwa [e5] at h
  · have h := zubLower_weaken (uc_pos r h7p) (uc_lt_one hr0 h7p).le
      (zubLower_local hr0 h7p d)
    rwa [e7] at h
  · rw [← hfm]
    exact le_tail hb hm5

/-- The numerical hypotheses for the lower bound `9` hold for `r ≥ 5/2`. -/
theorem nineLower_hyp {r : ℝ} (hr : 5 / 2 ≤ r) :
    NineLowerHyp ((2 : ℝ) ^ (-r)) ((3 : ℝ) ^ (-r)) ((5 : ℝ) ^ (-r)) ((7 : ℝ) ^ (-r))
      (tail (unitarySigma (-r)) 5) (tail (unitarySigma (-r)) 7) := by
  have hr1 : 1 < r := by linarith
  have hr5 : 11 / 5 ≤ r := by linarith
  have hr6 : 12 / 5 ≤ r := by linarith
  have hmul := unitarySigma_isMul (-r)
  have hb := usig_bdd hr1
  have h7p : Nat.Prime 7 := by norm_num
  have hx0 : 0 < (7 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  -- `7` is 5-rough, hence `1 + 7^(-r) = f 7 ≤ T`
  have hr7 : Rough 5 7 := by
    refine ⟨by norm_num, fun p hp hdvd => ?_⟩
    have hp7 : p = 7 := (Nat.prime_dvd_prime_iff_eq hp h7p).mp hdvd
    omega
  have hxT : 1 + (7 : ℝ) ^ (-r) ≤ tail (unitarySigma (-r)) 5 := by
    have hf7 : unitarySigma (-r) 7 = 1 + (7 : ℝ) ^ (-r) := by
      rw [usig_prime r h7p]
      norm_num
    rw [← hf7]
    exact le_tail hb hr7
  -- the primes `5` and `7` are mighty because `r ≥ 5/2`
  have hyp5 : ZubLowerHyp ((2 : ℝ) ^ (-r)) ((3 : ℝ) ^ (-r)) ((5 : ℝ) ^ (-r))
      (tail (unitarySigma (-r)) 5) :=
    { u0 := Real.rpow_pos_of_pos (by norm_num) _
      u_le := zubLower_c2 hr5
      v0 := Real.rpow_pos_of_pos (by norm_num) _
      v_le := zubLower_c3 hr5
      w0 := Real.rpow_pos_of_pos (by norm_num) _
      w_le_u := zubLower_c5_two hr5
      w_le_v := zubLower_c5_three hr5
      w_le_uu := zubLower_c5_four hr5
      T1 := one_le_tail hmul hb 5
      hT := five_mighty (by linarith) }
  have hyp6 : SixLowerHyp ((2 : ℝ) ^ (-r)) ((3 : ℝ) ^ (-r)) ((5 : ℝ) ^ (-r)) ((7 : ℝ) ^ (-r))
      (tail (unitarySigma (-r)) 5) (tail (unitarySigma (-r)) 7) :=
    { h5 := hyp5
      x0 := hx0
      x_le_u := sixLower_c7_two hr6
      x_le_v := sixLower_c7_three hr6
      x_le_w := sixLower_c7_five hr6
      x_le_uu := sixLower_c7_four hr6
      x_le_T := hxT
      T1' := one_le_tail hmul hb 7
      hT' := seven_mighty (by linarith) }
  have hK7 : (1 + ((5 : ℝ) ^ (-r)) ^ 2) *
      ((1 + ((7 : ℝ) ^ (-r)) ^ 2) * tail (unitarySigma (-r)) 7) < 1 + (7 : ℝ) ^ (-r) := by
    have h := ten_seven_strong hr
    rwa [mul_assoc] at h
  have hK4 : (1 + ((2 : ℝ) ^ (-r)) ^ 3) * (1 + (5 : ℝ) ^ (-r)) * tail (unitarySigma (-r)) 5 <
      (1 + ((2 : ℝ) ^ (-r)) ^ 2) * (1 + (7 : ℝ) ^ (-r)) := by
    rw [ten_tail_five_eq hr1]
    calc (1 + ((2 : ℝ) ^ (-r)) ^ 3) * (1 + (5 : ℝ) ^ (-r)) *
          ((1 + (7 : ℝ) ^ (-r)) * tail (unitarySigma (-r)) 7)
        = (1 + ((2 : ℝ) ^ (-r)) ^ 3) * (1 + (5 : ℝ) ^ (-r)) * tail (unitarySigma (-r)) 7 *
          (1 + (7 : ℝ) ^ (-r)) := by ring
      _ < (1 + ((2 : ℝ) ^ (-r)) ^ 2) * (1 + (7 : ℝ) ^ (-r)) :=
          mul_lt_mul_of_pos_right (ten_four_strong hr) (by linarith)
  exact { h6 := hyp6, hK7 := hK7, hK4 := hK4 }

/-- For `r ≥ 5/2` the closure of the range of `σ*_{-r}` has at least nine connected components. -/
theorem usig_nine_le_numComponents {r : ℝ} (hr : 5 / 2 ≤ r) :
    9 ≤ numComponents (closure (posRange (unitarySigma (-r)))) := by
  obtain ⟨hf1, hf2, hf6, -, -, hf30, hf42, hf60, hf84, hf210, hf420⟩ := tenLower_values r
  exact nineLower_final (nineLower_hyp hr) hf1 hf2 hf6 hf30 hf42 hf60 hf84 hf210 hf420
    (tenLower_factor (by linarith))

/-- For `r ≥ 5/2`, if `(1 + 9^(-r)) (1 + 25^(-r)) T_5 < 1 + 5^(-r)`, then the closure of the
range of `σ*_{-r}` has at least eleven connected components. -/
theorem usig_eleven_le_numComponents {r : ℝ} (hr : 5 / 2 ≤ r)
    (hS : (1 + ((3 : ℝ) ^ (-r)) ^ 2) * (1 + ((5 : ℝ) ^ (-r)) ^ 2) * tail (unitarySigma (-r)) 5 <
      1 + (5 : ℝ) ^ (-r)) :
    11 ≤ numComponents (closure (posRange (unitarySigma (-r)))) := by
  have hr' : ((5 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) ≤ r := by
    push_cast
    exact hr
  have huv : ((2 : ℝ) ^ (-r)) ^ 2 ≤ 1 / 2 * (3 : ℝ) ^ (-r) := by
    rw [sixUpper_two_sq]
    exact ten_ratio_le (a := 5) (b := 2) (by norm_num) hr' (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  obtain ⟨hf1, hf2, hf6, hf10, hf20, hf30, hf42, hf60, hf84, hf210, hf420⟩ := tenLower_values r
  exact tenLower_final { h9 := nineLower_hyp hr, uu_le_v := huv, hS := hS } hf1 hf2 hf6 hf10
    hf20 hf30 hf42 hf60 hf84 hf210 hf420 (tenLower_factor (by linarith))

end DivRanges
