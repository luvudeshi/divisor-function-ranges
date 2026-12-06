/-
The prime `5` and the unitary divisor function `σ*_{-r}`.

Write `T_5 = tail (unitarySigma (-r)) 5` for the supremum of `σ*_{-r}` over the 5-rough numbers.
The prime `5` is "mighty" (for the exponent `r`) if `(1 + 5^(-2r)) * T_5 < 1 + 5^(-r)`.

* `five_not_mighty`: for `1 < r ≤ 11/5` the prime `5` is not mighty;
* `five_mighty`: for `r ≥ 7/3` the prime `5` is mighty.

(The true threshold is `r ≈ 2.30827`.)  Both proofs rest on tables of certified floors
`⌊10^10 * q^(-a/b)⌋`, which were generated with exact integer arithmetic and are checked by the
kernel.
-/
import UnitaryRanges.ZubBasic

namespace DivRanges

open Set

/-! ### The certified tables -/

/-- The primes `q ∈ [5, 200]` with `⌊10^10 * q^(-11/5)⌋`. -/
def mightyTblA : List (ℕ × ℕ) :=
  [(5, 289911865), (7, 138287941), (11, 51160654), (13, 35426204), (17, 19634162), (19, 15372414),
   (23, 10097148), (29, 6063514), (31, 5236055), (37, 3547776), (41, 2830580), (43, 2548997),
   (47, 2095968), (53, 1609137), (59, 1270941), (61, 1181066), (67, 960805), (71, 845729),
   (73, 795590), (79, 668683), (83, 599830), (89, 514448), (97, 425698), (101, 389487),
   (103, 373042), (107, 343048), (109, 329353), (113, 304247), (127, 235305), (131, 219787),
   (137, 199165), (139, 192915), (149, 165573), (151, 160786), (157, 147577), (163, 135889),
   (167, 128832), (173, 119206), (179, 110591), (181, 107921), (191, 95879), (193, 93707),
   (197, 89572), (199, 87603)]

/-- `⌊10^10 * 5^(-7/3)⌋`. -/
def mightyL5 : ℕ := 233921419

/-- The primes `q ∈ [7, 2000]` with `⌊10^10 * q^(-7/3)⌋`. -/
def mightyTblB : List (ℕ × ℕ) :=
  [(7, 106685297), (11, 37160687), (13, 25165110), (17, 13457132), (19, 10381057), (23, 6647143),
   (29, 3870240), (31, 3312501), (37, 2192111), (41, 1725192), (43, 1543738), (47, 1254406),
   (53, 947740), (59, 737924), (61, 682700), (67, 548477), (71, 479068), (73, 449000), (79, 373425),
   (83, 332775), (89, 282763), (97, 231312), (101, 210499), (103, 201085), (107, 183980),
   (109, 176199), (113, 161988), (127, 123345), (131, 114736), (137, 103351), (139, 99915),
   (149, 84963), (151, 82360), (157, 75202), (163, 68901), (167, 65112), (173, 59964), (179, 55378),
   (181, 53961), (191, 47598), (193, 46455), (197, 44283), (199, 43252), (211, 37728), (223, 33160),
   (227, 31813), (229, 31168), (233, 29934), (239, 28210), (241, 27666), (251, 25162), (257, 23813),
   (263, 22565), (269, 21408), (271, 21041), (277, 19993), (281, 19335), (283, 19018), (293, 17537),
   (307, 15728), (311, 15260), (313, 15033), (317, 14594), (331, 13194), (337, 12653), (347, 11818),
   (349, 11661), (353, 11355), (359, 10917), (367, 10370), (373, 9984), (379, 9620), (383, 9387),
   (389, 9052), (397, 8632), (401, 8433), (409, 8053), (419, 7612), (421, 7527), (431, 7126),
   (433, 7050), (439, 6827), (443, 6684), (449, 6477), (457, 6216), (461, 6091), (463, 6029),
   (467, 5910), (479, 5570), (487, 5359), (491, 5257), (499, 5063), (503, 4969), (509, 4834),
   (521, 4578), (523, 4537), (541, 4193), (547, 4086), (557, 3917), (563, 3820), (569, 3727),
   (571, 3696), (577, 3607), (587, 3466), (593, 3384), (599, 3306), (601, 3280), (607, 3205),
   (613, 3132), (617, 3085), (619, 3062), (631, 2928), (641, 2822), (643, 2802), (647, 2761),
   (653, 2703), (659, 2646), (661, 2627), (673, 2519), (677, 2484), (683, 2434), (691, 2368),
   (701, 2290), (709, 2230), (719, 2159), (727, 2104), (733, 2064), (739, 2025), (743, 1999),
   (751, 1950), (757, 1914), (761, 1891), (769, 1845), (773, 1823), (787, 1748), (797, 1697),
   (809, 1639), (811, 1630), (821, 1584), (823, 1575), (827, 1557), (829, 1548), (839, 1506),
   (853, 1449), (857, 1433), (859, 1425), (863, 1410), (877, 1358), (881, 1343), (883, 1336),
   (887, 1322), (907, 1255), (911, 1242), (919, 1217), (929, 1187), (937, 1163), (941, 1152),
   (947, 1135), (953, 1118), (967, 1081), (971, 1071), (977, 1055), (983, 1040), (991, 1021),
   (997, 1007), (1009, 979), (1013, 970), (1019, 957), (1021, 952), (1031, 931), (1033, 927),
   (1039, 914), (1049, 894), (1051, 890), (1061, 870), (1063, 867), (1069, 855), (1087, 823),
   (1091, 816), (1093, 812), (1097, 805), (1103, 795), (1109, 785), (1117, 772), (1123, 762),
   (1129, 753), (1151, 720), (1153, 717), (1163, 703), (1171, 691), (1181, 678), (1187, 670),
   (1193, 662), (1201, 652), (1213, 637), (1217, 632), (1223, 625), (1229, 618), (1231, 615),
   (1237, 608), (1249, 595), (1259, 584), (1277, 565), (1279, 563), (1283, 559), (1289, 553),
   (1291, 551), (1297, 545), (1301, 541), (1303, 539), (1307, 535), (1319, 524), (1321, 522),
   (1327, 516), (1361, 487), (1367, 482), (1373, 477), (1381, 470), (1399, 456), (1409, 449),
   (1423, 439), (1427, 436), (1429, 434), (1433, 431), (1439, 427), (1447, 422), (1451, 419),
   (1453, 418), (1459, 414), (1471, 406), (1481, 399), (1483, 398), (1487, 396), (1489, 394),
   (1493, 392), (1499, 388), (1511, 381), (1523, 374), (1531, 370), (1543, 363), (1549, 360),
   (1553, 358), (1559, 354), (1567, 350), (1571, 348), (1579, 344), (1583, 342), (1597, 335),
   (1601, 333), (1607, 330), (1609, 329), (1613, 327), (1619, 324), (1621, 323), (1627, 321),
   (1637, 316), (1657, 307), (1663, 305), (1667, 303), (1669, 302), (1693, 292), (1697, 291),
   (1699, 290), (1709, 286), (1721, 281), (1723, 280), (1733, 277), (1741, 274), (1747, 272),
   (1753, 269), (1759, 267), (1777, 261), (1783, 259), (1787, 258), (1789, 257), (1801, 253),
   (1811, 250), (1823, 246), (1831, 243), (1847, 238), (1861, 234), (1867, 232), (1871, 231),
   (1873, 231), (1877, 230), (1879, 229), (1889, 226), (1901, 223), (1907, 221), (1913, 220),
   (1931, 215), (1933, 214), (1949, 210), (1951, 210), (1973, 204), (1979, 203), (1987, 201),
   (1993, 200), (1997, 199), (1999, 198)]

/-- `mightyTblA` lists exactly the primes in `[5, 200]`, with certified values
`⌊10^10 * q^(-11/5)⌋`. -/
theorem mightyTblA_tblOK : tblOK 11 5 (10 ^ 10) 4 200 15 mightyTblA = true := by decide +kernel

/-- For the entry `(5, L)` of `mightyTblA`, the later entries have `∑ L' ≥ L + 1`; numerically,
`∑_{7 ≤ q ≤ 200} (5/q)^(11/5) = 1.0527… ≥ 1`. -/
theorem mightyTblA_sufOK : denSufOK 6 mightyTblA = true := by decide +kernel

/-- `(5, mightyL5) :: mightyTblB` lists exactly the primes in `[5, 2000]`, with certified values
`⌊10^10 * q^(-7/3)⌋`. -/
theorem mightyTblB_tblOK :
    tblOK 7 3 (10 ^ 10) 4 2000 45 ((5, mightyL5) :: mightyTblB) = true := by decide +kernel

/-- The numeric inequality `(∑_{5 < q ≤ 2000} (L_q + 1) + 10^10 / 25000) / L_5 ≤ 19/20`;
the left-hand side is `0.94861…`. -/
theorem mightyTblB_sum :
    20 * ((mightyTblB.map fun x => x.2 + 1).sum + 400000) ≤ 19 * mightyL5 := by decide +kernel

/-! ### The prime 5 is not mighty for `r ≤ 11/5` -/

/-- For `1 < r ≤ 11/5` the prime 5 is not mighty. -/
theorem five_not_mighty {r : ℝ} (hr1 : 1 < r) (hr : r ≤ 11 / 5) :
    1 + (5 : ℝ) ^ (-r) ≤ (1 + ((5 : ℝ) ^ (-r)) ^ 2) * tail (unitarySigma (-r)) 5 := by
  have hr' : r ≤ ((11 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) := by
    simpa using hr
  -- finitely many primes `q' > 5` with `5^(-r) ≤ ∑ q'^(-r)`
  obtain ⟨F, hF, hsum⟩ := density_of_table (by norm_num) (by norm_num) mightyTblA_tblOK
    mightyTblA_sufOK hr' (q := 5) Nat.prime_five (by norm_num) (by norm_num) (by norm_num)
  have hsum' : (5 : ℝ) ^ (-r) ≤ ∑ q' ∈ F, (q' : ℝ) ^ (-r) := by
    simpa using hsum
  -- hence `1 + 5^(-r) ≤ T_5 ≤ (1 + 5^(-2r)) * T_5`
  have h1 := usig_one_add_sum_le_tail hr1 F hF
  have hT : 1 ≤ tail (unitarySigma (-r)) 5 :=
    one_le_tail (unitarySigma_isMul _) (usig_bdd hr1) 5
  have hc : 0 ≤ ((5 : ℝ) ^ (-r)) ^ 2 := sq_nonneg _
  nlinarith

/-! ### The prime 5 is mighty for `r ≥ 7/3`

For a 5-rough number `n` and `r ≥ 7/3` we have, with `c = 5^(-r)`,
`∑_{p ∣ n} p^(-r) = c * ∑ (5/p)^r ≤ c * ∑ (5/p)^(7/3) = c * 5^(7/3) * ∑_{p ∣ n} p^(-7/3)`.
The primes `p ≤ 2000` are bounded by the table and the primes `p > 2000` by
`p^(-7/3) ≤ (2/25) / p^2`, which gives `5^(7/3) * ∑_{p ∣ n} p^(-7/3) ≤ 19/20`.  Therefore
`σ*_{-r}(n) ≤ exp (19 c / 20) ≤ 1 / (1 - 19 c / 20)` and `T_5 ≤ 1 / (1 - 19 c / 20)`, which is
less than `(1 + c) / (1 + c^2)` because `c ≤ 5^(-7/3) < 1/39`. -/

/-- Summing upper bounds `S * g q ≤ L + 1` over a table. -/
theorem mighty_list_sum_le {S : ℝ} (g : ℕ → ℝ) (l : List (ℕ × ℕ))
    (h : ∀ x ∈ l, S * g x.1 ≤ (x.2 : ℝ) + 1) :
    S * ((l.map Prod.fst).map g).sum ≤ (((l.map fun x => x.2 + 1).sum : ℕ) : ℝ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one, mul_add]
    exact add_le_add (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- The facts read off from the table `(5, mightyL5) :: mightyTblB`. -/
theorem mightyTblB_val :
    ((mightyL5 : ℝ) ≤ (10 : ℝ) ^ 10 * (5 : ℝ) ^ (-((7 : ℝ) / 3)) ∧
      (10 : ℝ) ^ 10 * (5 : ℝ) ^ (-((7 : ℝ) / 3)) ≤ (mightyL5 : ℝ) + 1) ∧
    (mightyTblB.map Prod.fst).Nodup ∧
    (∀ q : ℕ, q.Prime → 5 < q → q ≤ 2000 → q ∈ mightyTblB.map Prod.fst) ∧
    ∀ x ∈ mightyTblB, (10 : ℝ) ^ 10 * (x.1 : ℝ) ^ (-((7 : ℝ) / 3)) ≤ (x.2 : ℝ) + 1 := by
  obtain ⟨hnd, hmem, hval⟩ := tblOK_sound (by norm_num) mightyTblB_tblOK
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hval
  rw [List.map_cons, List.nodup_cons] at hnd
  refine ⟨?_, hnd.2, ?_, ?_⟩
  · have h := hval (5, mightyL5) List.mem_cons_self
    simpa using h
  · intro q hq h5 h2000
    have h := (hmem q).mpr ⟨hq, by omega, h2000⟩
    rw [List.map_cons, List.mem_cons] at h
    rcases h with h | h
    · exact absurd h (by omega)
    · exact h
  · intro x hx
    exact (hval x (List.mem_cons_of_mem _ hx)).2

/-- `x^(-7/3) ≤ (2/25) / x^2` for `x ≥ 2000` (because `2000^(-1/3) ≤ 2/25`). -/
theorem mighty_rpow_le {x : ℝ} (hx : 2000 ≤ x) :
    x ^ (-((7 : ℝ) / 3)) ≤ 2 / 25 * (x ^ 2)⁻¹ := by
  have hx0 : 0 < x := by linarith
  have h0 : 0 ≤ x ^ (-((7 : ℝ) / 3)) := Real.rpow_nonneg hx0.le _
  -- compare the cubes: `x^(-7) ≤ (8/15625) * x^(-6)`
  have h1 : (x ^ (-((7 : ℝ) / 3))) ^ (3 : ℕ) = (x ^ (7 : ℕ))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_natCast, ← Real.rpow_neg hx0.le]
    norm_num
  have h2 : (x ^ (-((7 : ℝ) / 3))) ^ (3 : ℕ) ≤ (2 / 25 * (x ^ 2)⁻¹) ^ (3 : ℕ) := by
    have h6 : 0 ≤ x ^ 6 * (8 / 15625 * x - 1) := mul_nonneg (by positivity) (by linarith)
    have e : (2 / 25 * (x ^ 2)⁻¹) ^ (3 : ℕ) = (8 / 15625 * x) * (x ^ 7)⁻¹ := by
      field_simp
      ring
    rw [h1, e]
    have h7 : 0 < (x ^ 7)⁻¹ := by positivity
    nlinarith
  exact (pow_le_pow_iff_left₀ h0 (by positivity) (by norm_num)).mp h2

/-- `x^(-r) ≤ 5^(-r) * (5^(7/3) * x^(-7/3))` for `x ≥ 5` and `r ≥ 7/3`: this is
`(5/x)^r ≤ (5/x)^(7/3)`. -/
theorem mighty_rpow_neg_le {r : ℝ} (hr : 7 / 3 ≤ r) {x : ℝ} (hx : 5 ≤ x) :
    x ^ (-r) ≤ (5 : ℝ) ^ (-r) * ((5 : ℝ) ^ ((7 : ℝ) / 3) * x ^ (-((7 : ℝ) / 3))) := by
  have hx0 : 0 < x := by linarith
  have h5 : (0 : ℝ) < 5 := by norm_num
  have hbase0 : 0 < 5 / x := div_pos h5 hx0
  have hbase1 : 5 / x ≤ 1 := (div_le_one hx0).mpr hx
  have h1 : (5 / x) ^ r ≤ (5 / x) ^ ((7 : ℝ) / 3) :=
    Real.rpow_le_rpow_of_exponent_ge hbase0 hbase1 hr
  have e1 : x ^ (-r) = (5 : ℝ) ^ (-r) * (5 / x) ^ r := by
    have h5r : (0 : ℝ) < (5 : ℝ) ^ r := Real.rpow_pos_of_pos h5 r
    have hxr : (0 : ℝ) < x ^ r := Real.rpow_pos_of_pos hx0 r
    rw [Real.div_rpow h5.le hx0.le, Real.rpow_neg h5.le, Real.rpow_neg hx0.le]
    field_simp
  have e2 : (5 / x) ^ ((7 : ℝ) / 3) = (5 : ℝ) ^ ((7 : ℝ) / 3) * x ^ (-((7 : ℝ) / 3)) := by
    rw [Real.div_rpow h5.le hx0.le, Real.rpow_neg hx0.le, div_eq_mul_inv]
  rw [e1, ← e2]
  exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg h5.le _)

/-- `10^10 * ∑_{p ∣ n} p^(-7/3) ≤ ∑_{5 < q ≤ 2000} (L_q + 1) + 10^10 / 25000` for every 5-rough
number `n`. -/
theorem mighty_sum_le {n : ℕ} (hn : Rough 5 n) :
    (10 : ℝ) ^ 10 * ∑ p ∈ n.primeFactors, (p : ℝ) ^ (-((7 : ℝ) / 3)) ≤
      (((mightyTblB.map fun x => x.2 + 1).sum : ℕ) : ℝ) + 400000 := by
  obtain ⟨-, hnd, hmem, hval⟩ := mightyTblB_val
  obtain ⟨hn0, hrough⟩ := hn
  have hg0 : ∀ m : ℕ, 0 ≤ (m : ℝ) ^ (-((7 : ℝ) / 3)) := fun m =>
    Real.rpow_nonneg (Nat.cast_nonneg m) _
  -- the prime factors `≤ 2000`: the table
  have hsmall : (10 : ℝ) ^ 10 *
      ∑ p ∈ n.primeFactors.filter (fun p => p ≤ 2000), (p : ℝ) ^ (-((7 : ℝ) / 3)) ≤
        (((mightyTblB.map fun x => x.2 + 1).sum : ℕ) : ℝ) := by
    have hsub : n.primeFactors.filter (fun p => p ≤ 2000) ⊆
        (mightyTblB.map Prod.fst).toFinset := by
      intro p hp
      rw [Finset.mem_filter] at hp
      have hpp := Nat.prime_of_mem_primeFactors hp.1
      have hpd := Nat.dvd_of_mem_primeFactors hp.1
      exact List.mem_toFinset.mpr (hmem p hpp (hrough p hpp hpd) hp.2)
    calc (10 : ℝ) ^ 10 *
          ∑ p ∈ n.primeFactors.filter (fun p => p ≤ 2000), (p : ℝ) ^ (-((7 : ℝ) / 3))
        ≤ (10 : ℝ) ^ 10 *
          ∑ p ∈ (mightyTblB.map Prod.fst).toFinset, (p : ℝ) ^ (-((7 : ℝ) / 3)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hg0 i
      _ = (10 : ℝ) ^ 10 *
          ((mightyTblB.map Prod.fst).map fun m : ℕ => (m : ℝ) ^ (-((7 : ℝ) / 3))).sum := by
          rw [List.sum_toFinset _ hnd]
      _ ≤ _ := mighty_list_sum_le _ mightyTblB hval
  -- the prime factors `> 2000`: comparison with `∑_{k > 2000} 1/k^2 ≤ 1/2000`
  have hlarge : ∑ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ 2000),
      (p : ℝ) ^ (-((7 : ℝ) / 3)) ≤ 1 / 25000 := by
    have hsub : n.primeFactors.filter (fun p => ¬ p ≤ 2000) ⊆ Finset.Ioc 2000 n := by
      intro p hp
      rw [Finset.mem_filter] at hp
      have hpd := Nat.dvd_of_mem_primeFactors hp.1
      exact Finset.mem_Ioc.mpr ⟨by omega, Nat.le_of_dvd hn0 hpd⟩
    have hterm : ∀ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ 2000),
        (p : ℝ) ^ (-((7 : ℝ) / 3)) ≤ 2 / 25 * ((p : ℝ) ^ 2)⁻¹ := by
      intro p hp
      rw [Finset.mem_filter] at hp
      have h2000 : (2000 : ℝ) ≤ p := by exact_mod_cast (by omega : 2000 ≤ p)
      exact mighty_rpow_le h2000
    have hsum : ∑ k ∈ Finset.Ioc 2000 n, ((k : ℝ) ^ 2)⁻¹ ≤ 1 / 2000 := by
      rcases le_total 2000 n with h | h
      · have h1 := sum_Ioc_inv_sq_le_sub (α := ℝ) (k := 2000) (n := n) (by norm_num) h
        have hn' : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
        have e : ((2000 : ℕ) : ℝ)⁻¹ = 1 / 2000 := by norm_num
        rw [e] at h1
        linarith
      · rw [Finset.Ioc_eq_empty_of_le h, Finset.sum_empty]
        norm_num
    calc ∑ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ 2000), (p : ℝ) ^ (-((7 : ℝ) / 3))
        ≤ ∑ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ 2000), 2 / 25 * ((p : ℝ) ^ 2)⁻¹ :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ k ∈ Finset.Ioc 2000 n, 2 / 25 * ((k : ℝ) ^ 2)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => by positivity
      _ = 2 / 25 * ∑ k ∈ Finset.Ioc 2000 n, ((k : ℝ) ^ 2)⁻¹ := by rw [Finset.mul_sum]
      _ ≤ 1 / 25000 := by linarith
  rw [← Finset.sum_filter_add_sum_filter_not n.primeFactors (fun p => p ≤ 2000), mul_add]
  have h10 : (10 : ℝ) ^ 10 * ∑ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ 2000),
      (p : ℝ) ^ (-((7 : ℝ) / 3)) ≤ (10 : ℝ) ^ 10 * (1 / 25000) :=
    mul_le_mul_of_nonneg_left hlarge (by positivity)
  have e : (10 : ℝ) ^ 10 * (1 / 25000) = 400000 := by norm_num
  linarith

/-- `5^(-r) ≤ 1/40` for `r ≥ 7/3`. -/
theorem mighty_five_rpow_le {r : ℝ} (hr : 7 / 3 ≤ r) : (5 : ℝ) ^ (-r) ≤ 1 / 40 := by
  obtain ⟨⟨-, hL5hi⟩, -, -, -⟩ := mightyTblB_val
  have hL : (mightyL5 : ℝ) = 233921419 := by norm_num [mightyL5]
  have hc1 : (5 : ℝ) ^ (-r) ≤ (5 : ℝ) ^ (-((7 : ℝ) / 3)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h1 : (10 : ℝ) ^ 10 * (5 : ℝ) ^ (-r) ≤ (mightyL5 : ℝ) + 1 :=
    (mul_le_mul_of_nonneg_left hc1 (by positivity)).trans hL5hi
  rw [hL] at h1
  linarith

/-- For `r ≥ 7/3` and every 5-rough number `n`: `∑_{p ∣ n} p^(-r) ≤ (19/20) * 5^(-r)`. -/
theorem mighty_sum_rpow_le {r : ℝ} (hr : 7 / 3 ≤ r) {n : ℕ} (hn : Rough 5 n) :
    ∑ p ∈ n.primeFactors, (p : ℝ) ^ (-r) ≤ (5 : ℝ) ^ (-r) * (19 / 20) := by
  obtain ⟨⟨hL5lo, -⟩, -, -, -⟩ := mightyTblB_val
  have h5 : (0 : ℝ) < 5 := by norm_num
  have hc0 : 0 < (5 : ℝ) ^ (-r) := Real.rpow_pos_of_pos h5 _
  have hK0 : 0 < (5 : ℝ) ^ ((7 : ℝ) / 3) := Real.rpow_pos_of_pos h5 _
  have hL0 : (0 : ℝ) < mightyL5 := by norm_num [mightyL5]
  -- `5^(7/3) * L_5 ≤ 10^10`
  have hKL : (5 : ℝ) ^ ((7 : ℝ) / 3) * (mightyL5 : ℝ) ≤ (10 : ℝ) ^ 10 := by
    have h1 : (5 : ℝ) ^ ((7 : ℝ) / 3) * (5 : ℝ) ^ (-((7 : ℝ) / 3)) = 1 := by
      rw [← Real.rpow_add h5, add_neg_cancel, Real.rpow_zero]
    calc (5 : ℝ) ^ ((7 : ℝ) / 3) * (mightyL5 : ℝ)
        ≤ (5 : ℝ) ^ ((7 : ℝ) / 3) * ((10 : ℝ) ^ 10 * (5 : ℝ) ^ (-((7 : ℝ) / 3))) :=
          mul_le_mul_of_nonneg_left hL5lo hK0.le
      _ = (10 : ℝ) ^ 10 * ((5 : ℝ) ^ ((7 : ℝ) / 3) * (5 : ℝ) ^ (-((7 : ℝ) / 3))) := by ring
      _ = (10 : ℝ) ^ 10 := by rw [h1, mul_one]
  -- the kernel-checked numeric inequality
  have hnum : (((mightyTblB.map fun x => x.2 + 1).sum : ℕ) : ℝ) + 400000 ≤
      19 / 20 * (mightyL5 : ℝ) := by
    have h' : (20 : ℝ) * ((((mightyTblB.map fun x => x.2 + 1).sum : ℕ) : ℝ) + 400000) ≤
        19 * (mightyL5 : ℝ) := by exact_mod_cast mightyTblB_sum
    linarith
  have hsum := mighty_sum_le hn
  have hS0 : 0 ≤ ∑ p ∈ n.primeFactors, (p : ℝ) ^ (-((7 : ℝ) / 3)) :=
    Finset.sum_nonneg fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _
  -- `5^(7/3) * ∑_{p ∣ n} p^(-7/3) ≤ 19/20`
  have h2 : (5 : ℝ) ^ ((7 : ℝ) / 3) * ∑ p ∈ n.primeFactors, (p : ℝ) ^ (-((7 : ℝ) / 3)) ≤
      19 / 20 := by
    have h3 : ((5 : ℝ) ^ ((7 : ℝ) / 3) * ∑ p ∈ n.primeFactors, (p : ℝ) ^ (-((7 : ℝ) / 3))) *
        (mightyL5 : ℝ) ≤ 19 / 20 * (mightyL5 : ℝ) := by
      calc ((5 : ℝ) ^ ((7 : ℝ) / 3) * ∑ p ∈ n.primeFactors, (p : ℝ) ^ (-((7 : ℝ) / 3))) *
            (mightyL5 : ℝ)
          = ((5 : ℝ) ^ ((7 : ℝ) / 3) * (mightyL5 : ℝ)) *
            ∑ p ∈ n.primeFactors, (p : ℝ) ^ (-((7 : ℝ) / 3)) := by ring
        _ ≤ (10 : ℝ) ^ 10 * ∑ p ∈ n.primeFactors, (p : ℝ) ^ (-((7 : ℝ) / 3)) :=
            mul_le_mul_of_nonneg_right hKL hS0
        _ ≤ 19 / 20 * (mightyL5 : ℝ) := hsum.trans hnum
    exact le_of_mul_le_mul_right h3 hL0
  -- termwise comparison of the exponents `r` and `7/3`
  have hterm : ∀ p ∈ n.primeFactors, (p : ℝ) ^ (-r) ≤
      (5 : ℝ) ^ (-r) * ((5 : ℝ) ^ ((7 : ℝ) / 3) * (p : ℝ) ^ (-((7 : ℝ) / 3))) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have h5p : (5 : ℝ) ≤ p := by exact_mod_cast (hn.2 p hpp hpd).le
    exact mighty_rpow_neg_le hr h5p
  calc ∑ p ∈ n.primeFactors, (p : ℝ) ^ (-r)
      ≤ ∑ p ∈ n.primeFactors,
          (5 : ℝ) ^ (-r) * ((5 : ℝ) ^ ((7 : ℝ) / 3) * (p : ℝ) ^ (-((7 : ℝ) / 3))) :=
        Finset.sum_le_sum hterm
    _ = (5 : ℝ) ^ (-r) *
          ((5 : ℝ) ^ ((7 : ℝ) / 3) * ∑ p ∈ n.primeFactors, (p : ℝ) ^ (-((7 : ℝ) / 3))) := by
        rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ (5 : ℝ) ^ (-r) * (19 / 20) := mul_le_mul_of_nonneg_left h2 hc0.le

/-- For `r ≥ 7/3`: `T_5 ≤ 1 / (1 - (19/20) * 5^(-r))`. -/
theorem mighty_tail_le {r : ℝ} (hr : 7 / 3 ≤ r) :
    tail (unitarySigma (-r)) 5 ≤ 1 / (1 - (5 : ℝ) ^ (-r) * (19 / 20)) := by
  have hr0 : (0 : ℝ) < r := by linarith
  have hc0 : 0 < (5 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  have hc2 := mighty_five_rpow_le hr
  refine tail_le_of_forall fun n hn => ?_
  calc unitarySigma (-r) n ≤ Real.exp (∑ p ∈ n.primeFactors, (p : ℝ) ^ (-r)) :=
        usig_le_exp_sum hr0 hn.1
    _ ≤ Real.exp ((5 : ℝ) ^ (-r) * (19 / 20)) := Real.exp_le_exp.mpr (mighty_sum_rpow_le hr hn)
    _ ≤ 1 / (1 - (5 : ℝ) ^ (-r) * (19 / 20)) :=
        Real.exp_bound_div_one_sub_of_interval (by positivity) (by linarith)

/-- For `r ≥ 7/3` the prime 5 is mighty. -/
theorem five_mighty {r : ℝ} (hr : 7 / 3 ≤ r) :
    (1 + ((5 : ℝ) ^ (-r)) ^ 2) * tail (unitarySigma (-r)) 5 < 1 + (5 : ℝ) ^ (-r) := by
  have hT := mighty_tail_le hr
  have hc2 := mighty_five_rpow_le hr
  have hc0 : 0 < (5 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  generalize (5 : ℝ) ^ (-r) = c at hT hc2 hc0 ⊢
  have hpos : 0 < 1 - c * (19 / 20) := by linarith
  calc (1 + c ^ 2) * tail (unitarySigma (-r)) 5
      ≤ (1 + c ^ 2) * (1 / (1 - c * (19 / 20))) := mul_le_mul_of_nonneg_left hT (by positivity)
    _ < 1 + c := by
        -- `1 + c^2 < (1 + c) * (1 - 19 c / 20)` is `39 c^2 < c`
        rw [mul_one_div, div_lt_iff₀ hpos]
        nlinarith [mul_pos hc0 (by linarith : (0 : ℝ) < 1 - 39 * c)]

end DivRanges
