/-
Main results: the numbers of connected components of the closures of the ranges of the unitary
divisor function `σ*_{-r}` and of the divisor function `σ_{-r}` are not monotone in `r`.
-/
import UnitaryRanges.Certificates

namespace DivRanges

/-- `N*(t)`: the number of connected components of the closure of the range of the unitary
divisor function `σ*_t` (Defant's notation). -/
noncomputable def Nstar (t : ℝ) : ℕ∞ := numComponents (closure (posRange (unitarySigma t)))

/-- `C_r`: the number of connected components of the closure of the range of `σ_{-r}`
(the notation of Sanna, Zubrilina, and Achenjang–Berger). -/
noncomputable def Cnum (r : ℝ) : ℕ∞ := numComponents (closure (posRange (sigmaR (-r))))

/-! ### The unitary divisor function -/

/-- `N*(-43/10) = 251`. -/
theorem Nstar_43_10 : Nstar (-(43 / 10)) = 251 := by
  have h := UCert.sound 43 10 certU430 (by norm_num) (by norm_num) (by norm_num) certU430_check
  have e : (-(((43 : ℕ) : ℝ) / ((10 : ℕ) : ℝ))) = (-(43 / 10) : ℝ) := by norm_num
  rw [e] at h
  exact h

/-- `N*(-431/100) = 253`. -/
theorem Nstar_431_100 : Nstar (-(431 / 100)) = 253 := by
  have h := UCert.sound 431 100 certU431 (by norm_num) (by norm_num) (by norm_num) certU431_check
  have e : (-(((431 : ℕ) : ℝ) / ((100 : ℕ) : ℝ))) = (-(431 / 100) : ℝ) := by norm_num
  rw [e] at h
  exact h

/-- `N*(-95/22) = 252`. -/
theorem Nstar_95_22 : Nstar (-(95 / 22)) = 252 := by
  have h := UCert.sound 95 22 certU95 (by norm_num) (by norm_num) (by norm_num) certU95_check
  have e : (-(((95 : ℕ) : ℝ) / ((22 : ℕ) : ℝ))) = (-(95 / 22) : ℝ) := by norm_num
  rw [e] at h
  exact h

/-- `N*(-108/25) = 251`. -/
theorem Nstar_108_25 : Nstar (-(108 / 25)) = 251 := by
  have h := UCert.sound 108 25 certU432 (by norm_num) (by norm_num) (by norm_num) certU432_check
  have e : (-(((108 : ℕ) : ℝ) / ((25 : ℕ) : ℝ))) = (-(108 / 25) : ℝ) := by norm_num
  rw [e] at h
  exact h

/-- **Defant's Conjecture 3.2 (arXiv:1507.02654) is false**: `r ↦ N*(-r)` is not monotonically
increasing on `(1, ∞)`. -/
theorem Nstar_not_monotone :
    ¬ ∀ r s : ℝ, 1 < r → r ≤ s → Nstar (-r) ≤ Nstar (-s) := by
  intro h
  have h1 := h (431 / 100) (108 / 25) (by norm_num) (by norm_num)
  rw [Nstar_431_100, Nstar_108_25] at h1
  exact absurd h1 (by decide)

/-- The level set `E*_251 = {t : N*(t) = 251}` is not an interval: it contains `-108/25` and
`-43/10` but not `-431/100`. -/
theorem Nstar_levelSet_not_ordConnected : ¬ Set.OrdConnected {t : ℝ | Nstar t = 251} := by
  intro h
  have h1 : (-(431 / 100) : ℝ) ∈ {t : ℝ | Nstar t = 251} :=
    h.out (x := -(108 / 25)) Nstar_108_25 (y := -(43 / 10)) Nstar_43_10
      ⟨by norm_num, by norm_num⟩
  change Nstar (-(431 / 100)) = 251 at h1
  rw [Nstar_431_100] at h1
  exact absurd h1 (by decide)

/-! ### The ordinary divisor function -/

/-- `C_{43/10} = 251`. -/
theorem Cnum_43_10 : Cnum (43 / 10) = 251 := by
  have h := OCert.sound 43 10 certO430 (by norm_num) (by norm_num) (by norm_num) certO430_check
  have e : (-(((43 : ℕ) : ℝ) / ((10 : ℕ) : ℝ))) = (-(43 / 10) : ℝ) := by norm_num
  rw [e] at h
  exact h

/-- `C_{431/100} = 253`. -/
theorem Cnum_431_100 : Cnum (431 / 100) = 253 := by
  have h := OCert.sound 431 100 certO431 (by norm_num) (by norm_num) (by norm_num) certO431_check
  have e : (-(((431 : ℕ) : ℝ) / ((100 : ℕ) : ℝ))) = (-(431 / 100) : ℝ) := by norm_num
  rw [e] at h
  exact h

/-- `C_{95/22} = 252`. -/
theorem Cnum_95_22 : Cnum (95 / 22) = 252 := by
  have h := OCert.sound 95 22 certO95 (by norm_num) (by norm_num) (by norm_num) certO95_check
  have e : (-(((95 : ℕ) : ℝ) / ((22 : ℕ) : ℝ))) = (-(95 / 22) : ℝ) := by norm_num
  rw [e] at h
  exact h

/-- `C_{108/25} = 251`. -/
theorem Cnum_108_25 : Cnum (108 / 25) = 251 := by
  have h := OCert.sound 108 25 certO432 (by norm_num) (by norm_num) (by norm_num) certO432_check
  have e : (-(((108 : ℕ) : ℝ) / ((25 : ℕ) : ℝ))) = (-(108 / 25) : ℝ) := by norm_num
  rw [e] at h
  exact h

/-- **The monotonicity conjecture of Achenjang and Berger is false**: `r ↦ C_r` is not monotone
on `(1, ∞)`.  (It is not monotonically increasing; it is not monotonically decreasing either,
since `C_{43/10} = 251 < 253 = C_{431/100}`.) -/
theorem Cnum_not_monotone :
    (¬ ∀ r s : ℝ, 1 < r → r ≤ s → Cnum r ≤ Cnum s) ∧
    (¬ ∀ r s : ℝ, 1 < r → r ≤ s → Cnum s ≤ Cnum r) := by
  constructor
  · intro h
    have h1 := h (431 / 100) (108 / 25) (by norm_num) (by norm_num)
    rw [Cnum_431_100, Cnum_108_25] at h1
    exact absurd h1 (by decide)
  · intro h
    have h1 := h (43 / 10) (431 / 100) (by norm_num) (by norm_num)
    rw [Cnum_43_10, Cnum_431_100] at h1
    exact absurd h1 (by decide)

/-- The level set `{r : C_r = 251}` is not an interval. -/
theorem Cnum_levelSet_not_ordConnected : ¬ Set.OrdConnected {r : ℝ | Cnum r = 251} := by
  intro h
  have h1 : (431 / 100 : ℝ) ∈ {r : ℝ | Cnum r = 251} :=
    h.out (x := 43 / 10) Cnum_43_10 (y := 108 / 25) Cnum_108_25 ⟨by norm_num, by norm_num⟩
  change Cnum (431 / 100) = 251 at h1
  rw [Cnum_431_100] at h1
  exact absurd h1 (by decide)

/-- The same for the exponents `r > 1`: the set `{r > 1 : C_r = 251}` is not an interval. -/
theorem Cnum_levelSet_Ioi_not_ordConnected :
    ¬ Set.OrdConnected {r : ℝ | 1 < r ∧ Cnum r = 251} := by
  intro h
  have h1 : (431 / 100 : ℝ) ∈ {r : ℝ | 1 < r ∧ Cnum r = 251} :=
    h.out (x := 43 / 10) ⟨by norm_num, Cnum_43_10⟩ (y := 108 / 25) ⟨by norm_num, Cnum_108_25⟩
      ⟨by norm_num, by norm_num⟩
  have h2 : Cnum (431 / 100) = 251 := h1.2
  rw [Cnum_431_100] at h2
  exact absurd h2 (by decide)

end DivRanges
