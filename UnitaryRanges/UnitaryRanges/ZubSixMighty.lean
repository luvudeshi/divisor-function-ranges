/-
The prime `7` and the unitary divisor function `σ*_{-r}`.

Write `T_7 = tail (unitarySigma (-r)) 7` for the supremum of `σ*_{-r}` over the 7-rough numbers.
The prime `7` is "mighty" (for the exponent `r`) if `(1 + 7^(-2r)) * T_7 < 1 + 7^(-r)`.

* `seven_not_mighty`: for `1 < r ≤ 12/5` the prime `7` is not mighty;
* `seven_mighty`: for `r ≥ 49/20` the prime `7` is mighty.

(Numerically, the true threshold is `r ≈ 2.42827`; this value is not used and not proved here.)
Both proofs rest on tables of certified floors `⌊10^10 * q^(-a/b)⌋`, which were generated with
exact integer arithmetic and are checked by the kernel.  The arguments are the same as for the
prime `5` in `UnitaryRanges/ZubMighty.lean`.
-/
import UnitaryRanges.ZubMighty

namespace DivRanges

open Set

/-! ### The certified tables -/

/-- The primes `q ∈ [7, 500]` with `⌊10^10 * q^(-12/5)⌋`. -/
def sixMightyTblA : List (ℕ × ℕ) :=
  [(7, 93705418), (11, 31670692), (13, 21209769), (17, 11140959), (19, 8530831), (23, 5393282),
   (29, 3092037), (31, 2634704), (37, 1723121), (41, 1346848), (43, 1201367), (47, 970432),
   (53, 727340), (59, 562283), (61, 519049), (67, 414400), (71, 360562), (73, 337306), (79, 279058),
   (83, 247863), (89, 209635), (97, 170509), (101, 154749), (103, 147635), (107, 134734),
   (109, 128877), (113, 118198), (127, 89304), (131, 82898), (137, 74451), (139, 71905),
   (149, 60862), (151, 58946), (157, 53683), (163, 49062), (167, 46289), (173, 42529), (179, 39187),
   (181, 38156), (191, 33536), (193, 32708), (197, 31137), (199, 30391), (211, 26407), (223, 23124),
   (227, 22158), (229, 21696), (233, 20813), (239, 19581), (241, 19193), (251, 17409), (257, 16449),
   (263, 15563), (269, 14743), (271, 14483), (277, 13741), (281, 13277), (283, 13053), (293, 12009),
   (307, 10736), (311, 10408), (313, 10249), (317, 9941), (331, 8962), (337, 8583), (347, 8002),
   (349, 7892), (353, 7679), (359, 7375), (367, 6995), (373, 6728), (379, 6475), (383, 6314),
   (389, 6083), (397, 5792), (401, 5655), (409, 5393), (419, 5089), (421, 5031), (431, 4756),
   (433, 4703), (439, 4550), (443, 4452), (449, 4311), (457, 4132), (461, 4046), (463, 4005),
   (467, 3923), (479, 3691), (487, 3547), (491, 3478), (499, 3346)]

/-- `⌊10^10 * 7^(-49/20)⌋`. -/
def sixMightyL7 : ℕ := 85017788

/-- The primes `q ∈ [11, 2000]` with `⌊10^10 * q^(-49/20)⌋`. -/
def sixMightyTblB : List (ℕ × ℕ) :=
  [(11, 28092340), (13, 18656870), (17, 9669413), (19, 7362980), (23, 4610699), (29, 2612912),
   (31, 2219033), (37, 1438486), (41, 1118612), (43, 995410), (47, 800497), (53, 596381),
   (59, 458577), (61, 422612), (67, 335827), (71, 291351), (73, 272181), (79, 224291), (83, 198727),
   (89, 167492), (97, 135646), (101, 122860), (103, 117097), (107, 106662), (109, 101930),
   (113, 93316), (127, 70094), (131, 64965), (137, 58214), (139, 56184), (149, 47390), (151, 45867),
   (157, 41691), (163, 38031), (167, 35838), (173, 32869), (179, 30235), (181, 29423), (191, 25791),
   (193, 25141), (197, 23908), (199, 23324), (211, 20207), (223, 17646), (227, 16894), (229, 16534),
   (233, 15848), (239, 14891), (241, 14590), (251, 13206), (257, 12464), (263, 11778), (269, 11145),
   (271, 10945), (277, 10373), (281, 10015), (283, 9842), (293, 9040), (307, 8063), (311, 7811),
   (313, 7689), (317, 7454), (331, 6705), (337, 6416), (347, 5973), (349, 5889), (353, 5727),
   (359, 5495), (367, 5206), (373, 5003), (379, 4812), (383, 4689), (389, 4514), (397, 4295),
   (401, 4190), (409, 3992), (419, 3763), (421, 3719), (431, 3511), (433, 3472), (439, 3357),
   (443, 3283), (449, 3176), (457, 3042), (461, 2978), (463, 2946), (467, 2885), (479, 2711),
   (487, 2603), (491, 2551), (499, 2452), (503, 2405), (509, 2336), (521, 2206), (523, 2186),
   (541, 2012), (547, 1958), (557, 1873), (563, 1824), (569, 1778), (571, 1762), (577, 1718),
   (587, 1647), (593, 1607), (599, 1567), (601, 1555), (607, 1517), (613, 1481), (617, 1458),
   (619, 1446), (631, 1380), (641, 1327), (643, 1317), (647, 1298), (653, 1269), (659, 1240),
   (661, 1231), (673, 1178), (677, 1161), (683, 1136), (691, 1104), (701, 1066), (709, 1037),
   (719, 1002), (727, 975), (733, 956), (739, 937), (743, 924), (751, 900), (757, 883), (761, 872),
   (769, 850), (773, 839), (787, 803), (797, 778), (809, 750), (811, 746), (821, 724), (823, 719),
   (827, 711), (829, 707), (839, 686), (853, 659), (857, 651), (859, 648), (863, 640), (877, 616),
   (881, 609), (883, 605), (887, 599), (907, 567), (911, 561), (919, 549), (929, 535), (937, 523),
   (941, 518), (947, 510), (953, 502), (967, 484), (971, 480), (977, 472), (983, 465), (991, 456),
   (997, 449), (1009, 436), (1013, 432), (1019, 426), (1021, 424), (1031, 414), (1033, 412),
   (1039, 406), (1049, 397), (1051, 395), (1061, 386), (1063, 384), (1069, 379), (1087, 364),
   (1091, 360), (1093, 359), (1097, 356), (1103, 351), (1109, 346), (1117, 340), (1123, 336),
   (1129, 331), (1151, 316), (1153, 315), (1163, 308), (1171, 303), (1181, 297), (1187, 293),
   (1193, 289), (1201, 285), (1213, 278), (1217, 276), (1223, 272), (1229, 269), (1231, 268),
   (1237, 265), (1249, 259), (1259, 254), (1277, 245), (1279, 244), (1283, 242), (1289, 239),
   (1291, 238), (1297, 236), (1301, 234), (1303, 233), (1307, 231), (1319, 226), (1321, 225),
   (1327, 223), (1361, 209), (1367, 207), (1373, 205), (1381, 202), (1399, 196), (1409, 192),
   (1423, 188), (1427, 186), (1429, 186), (1433, 185), (1439, 183), (1447, 180), (1451, 179),
   (1453, 178), (1459, 177), (1471, 173), (1481, 170), (1483, 170), (1487, 168), (1489, 168),
   (1493, 167), (1499, 165), (1511, 162), (1523, 159), (1531, 157), (1543, 154), (1549, 152),
   (1553, 151), (1559, 150), (1567, 148), (1571, 147), (1579, 145), (1583, 144), (1597, 141),
   (1601, 141), (1607, 139), (1609, 139), (1613, 138), (1619, 137), (1621, 136), (1627, 135),
   (1637, 133), (1657, 129), (1663, 128), (1667, 127), (1669, 127), (1693, 122), (1697, 122),
   (1699, 121), (1709, 120), (1721, 118), (1723, 117), (1733, 116), (1741, 114), (1747, 113),
   (1753, 112), (1759, 111), (1777, 109), (1783, 108), (1787, 107), (1789, 107), (1801, 105),
   (1811, 104), (1823, 102), (1831, 101), (1847, 99), (1861, 97), (1867, 96), (1871, 96),
   (1873, 96), (1877, 95), (1879, 95), (1889, 94), (1901, 92), (1907, 91), (1913, 91), (1931, 89),
   (1933, 88), (1949, 87), (1951, 86), (1973, 84), (1979, 83), (1987, 83), (1993, 82), (1997, 82),
   (1999, 81)]

/-- `sixMightyTblA` lists exactly the primes in `[7, 500]`, with certified values
`⌊10^10 * q^(-12/5)⌋`. -/
theorem sixMightyTblA_tblOK : tblOK 12 5 (10 ^ 10) 6 500 23 sixMightyTblA = true := by
  decide +kernel

/-- For the entry `(7, L)` of `sixMightyTblA`, the later entries have `∑ L' ≥ L + 1`;
numerically, `∑_{11 ≤ q ≤ 500} (7/q)^(12/5) = 1.0111… ≥ 1`. -/
theorem sixMightyTblA_sufOK : denSufOK 8 sixMightyTblA = true := by decide +kernel

/-- `(7, sixMightyL7) :: sixMightyTblB` lists exactly the primes in `[7, 2000]`, with certified
values `⌊10^10 * q^(-49/20)⌋`. -/
theorem sixMightyTblB_tblOK :
    tblOK 49 20 (10 ^ 10) 6 2000 45 ((7, sixMightyL7) :: sixMightyTblB) = true := by
  decide +kernel

/-- The numeric inequality `(∑_{7 < q ≤ 2000} (L_q + 1) + 165000) / L_7 ≤ 49/50`, where
`165000 = 10^10 * 33 / 2000000` accounts for the primes `> 2000`; the left-hand side is
`0.97046…`. -/
theorem sixMightyTblB_sum :
    50 * ((sixMightyTblB.map fun x => x.2 + 1).sum + 165000) ≤ 49 * sixMightyL7 := by
  decide +kernel

/-! ### The prime 7 is not mighty for `r ≤ 12/5` -/

/-- For `1 < r ≤ 12/5` the prime 7 is not mighty. -/
theorem seven_not_mighty {r : ℝ} (hr1 : 1 < r) (hr : r ≤ 12 / 5) :
    1 + (7 : ℝ) ^ (-r) ≤ (1 + ((7 : ℝ) ^ (-r)) ^ 2) * tail (unitarySigma (-r)) 7 := by
  have hr' : r ≤ ((12 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) := by
    simpa using hr
  have h7 : Nat.Prime 7 := by norm_num
  -- finitely many primes `q' > 7` with `7^(-r) ≤ ∑ q'^(-r)`
  obtain ⟨F, hF, hsum⟩ := density_of_table (by norm_num) (by norm_num) sixMightyTblA_tblOK
    sixMightyTblA_sufOK hr' (q := 7) h7 (by norm_num) (by norm_num) (by norm_num)
  have hsum' : (7 : ℝ) ^ (-r) ≤ ∑ q' ∈ F, (q' : ℝ) ^ (-r) := by
    simpa using hsum
  -- hence `1 + 7^(-r) ≤ T_7 ≤ (1 + 7^(-2r)) * T_7`
  have h1 := usig_one_add_sum_le_tail hr1 F hF
  have hT : 1 ≤ tail (unitarySigma (-r)) 7 :=
    one_le_tail (unitarySigma_isMul _) (usig_bdd hr1) 7
  have hc : 0 ≤ ((7 : ℝ) ^ (-r)) ^ 2 := sq_nonneg _
  nlinarith

/-! ### The prime 7 is mighty for `r ≥ 49/20`

For a 7-rough number `n` and `r ≥ 49/20` we have, with `c = 7^(-r)`,
`∑_{p ∣ n} p^(-r) = c * ∑ (7/p)^r ≤ c * ∑ (7/p)^(49/20) = c * 7^(49/20) * ∑_{p ∣ n} p^(-49/20)`.
The primes `p ≤ 2000` are bounded by the table and the primes `p > 2000` by
`p^(-49/20) ≤ (33/1000) / p^2`, which gives `7^(49/20) * ∑_{p ∣ n} p^(-49/20) ≤ 49/50`.
Therefore `σ*_{-r}(n) ≤ exp (49 c / 50) ≤ 1 / (1 - 49 c / 50)` and `T_7 ≤ 1 / (1 - 49 c / 50)`,
which is less than `(1 + c) / (1 + c^2)` because `c ≤ 7^(-49/20) ≤ 1/100 < 1/99`. -/

/-- The facts read off from the table `(7, sixMightyL7) :: sixMightyTblB`. -/
theorem sixMightyTblB_val :
    ((sixMightyL7 : ℝ) ≤ (10 : ℝ) ^ 10 * (7 : ℝ) ^ (-((49 : ℝ) / 20)) ∧
      (10 : ℝ) ^ 10 * (7 : ℝ) ^ (-((49 : ℝ) / 20)) ≤ (sixMightyL7 : ℝ) + 1) ∧
    (sixMightyTblB.map Prod.fst).Nodup ∧
    (∀ q : ℕ, q.Prime → 7 < q → q ≤ 2000 → q ∈ sixMightyTblB.map Prod.fst) ∧
    ∀ x ∈ sixMightyTblB, (10 : ℝ) ^ 10 * (x.1 : ℝ) ^ (-((49 : ℝ) / 20)) ≤ (x.2 : ℝ) + 1 := by
  obtain ⟨hnd, hmem, hval⟩ := tblOK_sound (by norm_num) sixMightyTblB_tblOK
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hval
  rw [List.map_cons, List.nodup_cons] at hnd
  refine ⟨?_, hnd.2, ?_, ?_⟩
  · have h := hval (7, sixMightyL7) List.mem_cons_self
    simpa using h
  · intro q hq h7 h2000
    have h := (hmem q).mpr ⟨hq, by omega, h2000⟩
    rw [List.map_cons, List.mem_cons] at h
    rcases h with h | h
    · exact absurd h (by omega)
    · exact h
  · intro x hx
    exact (hval x (List.mem_cons_of_mem _ hx)).2

/-- `x^(-49/20) ≤ (33/1000) / x^2` for `x ≥ 2000` (because `2000^(-9/20) ≤ 33/1000`). -/
theorem sixMighty_rpow_le {x : ℝ} (hx : 2000 ≤ x) :
    x ^ (-((49 : ℝ) / 20)) ≤ 33 / 1000 * (x ^ 2)⁻¹ := by
  have hx0 : 0 < x := by linarith
  have h0 : 0 ≤ x ^ (-((49 : ℝ) / 20)) := Real.rpow_nonneg hx0.le _
  -- compare the 20th powers: `x^(-49) ≤ (33/1000)^20 * x^(-40)`
  have h1 : (x ^ (-((49 : ℝ) / 20))) ^ (20 : ℕ) = (x ^ (49 : ℕ))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_natCast, ← Real.rpow_neg hx0.le]
    norm_num
  have h2 : (x ^ (-((49 : ℝ) / 20))) ^ (20 : ℕ) ≤ (33 / 1000 * (x ^ 2)⁻¹) ^ (20 : ℕ) := by
    -- `1 ≤ (33/1000)^20 * 2000^9 ≤ (33/1000)^20 * x^9`
    have hK : (1 : ℝ) ≤ (33 / 1000) ^ 20 * (2000 : ℝ) ^ 9 := by norm_num
    have h9 : (2000 : ℝ) ^ 9 ≤ x ^ 9 := pow_le_pow_left₀ (by norm_num) hx 9
    have h3 : (1 : ℝ) ≤ (33 / 1000) ^ 20 * x ^ 9 :=
      hK.trans (mul_le_mul_of_nonneg_left h9 (by positivity))
    have e : (33 / 1000 * (x ^ 2)⁻¹) ^ (20 : ℕ) =
        ((33 / 1000) ^ 20 * x ^ 9) * (x ^ 49)⁻¹ := by
      have e49 : x ^ 49 = x ^ 9 * (x ^ 2) ^ 20 := by ring
      have hx9 : x ^ 9 ≠ 0 := by positivity
      rw [e49, mul_pow, inv_pow, mul_inv, mul_assoc, mul_inv_cancel_left₀ hx9]
    rw [h1, e]
    exact le_mul_of_one_le_left (by positivity) h3
  exact (pow_le_pow_iff_left₀ h0 (by positivity) (by norm_num)).mp h2

/-- `x^(-r) ≤ 7^(-r) * (7^(49/20) * x^(-49/20))` for `x ≥ 7` and `r ≥ 49/20`: this is
`(7/x)^r ≤ (7/x)^(49/20)`. -/
theorem sixMighty_rpow_neg_le {r : ℝ} (hr : 49 / 20 ≤ r) {x : ℝ} (hx : 7 ≤ x) :
    x ^ (-r) ≤ (7 : ℝ) ^ (-r) * ((7 : ℝ) ^ ((49 : ℝ) / 20) * x ^ (-((49 : ℝ) / 20))) := by
  have hx0 : 0 < x := by linarith
  have h7 : (0 : ℝ) < 7 := by norm_num
  have hbase0 : 0 < 7 / x := div_pos h7 hx0
  have hbase1 : 7 / x ≤ 1 := (div_le_one hx0).mpr hx
  have h1 : (7 / x) ^ r ≤ (7 / x) ^ ((49 : ℝ) / 20) :=
    Real.rpow_le_rpow_of_exponent_ge hbase0 hbase1 hr
  have e1 : x ^ (-r) = (7 : ℝ) ^ (-r) * (7 / x) ^ r := by
    have h7r : (0 : ℝ) < (7 : ℝ) ^ r := Real.rpow_pos_of_pos h7 r
    have hxr : (0 : ℝ) < x ^ r := Real.rpow_pos_of_pos hx0 r
    rw [Real.div_rpow h7.le hx0.le, Real.rpow_neg h7.le, Real.rpow_neg hx0.le]
    field_simp
  have e2 : (7 / x) ^ ((49 : ℝ) / 20) = (7 : ℝ) ^ ((49 : ℝ) / 20) * x ^ (-((49 : ℝ) / 20)) := by
    rw [Real.div_rpow h7.le hx0.le, Real.rpow_neg hx0.le, div_eq_mul_inv]
  rw [e1, ← e2]
  exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg h7.le _)

/-- `10^10 * ∑_{p ∣ n} p^(-49/20) ≤ ∑_{7 < q ≤ 2000} (L_q + 1) + 10^10 * 33 / 2000000` for every
7-rough number `n`. -/
theorem sixMighty_sum_le {n : ℕ} (hn : Rough 7 n) :
    (10 : ℝ) ^ 10 * ∑ p ∈ n.primeFactors, (p : ℝ) ^ (-((49 : ℝ) / 20)) ≤
      (((sixMightyTblB.map fun x => x.2 + 1).sum : ℕ) : ℝ) + 165000 := by
  obtain ⟨-, hnd, hmem, hval⟩ := sixMightyTblB_val
  obtain ⟨hn0, hrough⟩ := hn
  have hg0 : ∀ m : ℕ, 0 ≤ (m : ℝ) ^ (-((49 : ℝ) / 20)) := fun m =>
    Real.rpow_nonneg (Nat.cast_nonneg m) _
  -- the prime factors `≤ 2000`: the table
  have hsmall : (10 : ℝ) ^ 10 *
      ∑ p ∈ n.primeFactors.filter (fun p => p ≤ 2000), (p : ℝ) ^ (-((49 : ℝ) / 20)) ≤
        (((sixMightyTblB.map fun x => x.2 + 1).sum : ℕ) : ℝ) := by
    have hsub : n.primeFactors.filter (fun p => p ≤ 2000) ⊆
        (sixMightyTblB.map Prod.fst).toFinset := by
      intro p hp
      rw [Finset.mem_filter] at hp
      have hpp := Nat.prime_of_mem_primeFactors hp.1
      have hpd := Nat.dvd_of_mem_primeFactors hp.1
      exact List.mem_toFinset.mpr (hmem p hpp (hrough p hpp hpd) hp.2)
    calc (10 : ℝ) ^ 10 *
          ∑ p ∈ n.primeFactors.filter (fun p => p ≤ 2000), (p : ℝ) ^ (-((49 : ℝ) / 20))
        ≤ (10 : ℝ) ^ 10 *
          ∑ p ∈ (sixMightyTblB.map Prod.fst).toFinset, (p : ℝ) ^ (-((49 : ℝ) / 20)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hg0 i
      _ = (10 : ℝ) ^ 10 *
          ((sixMightyTblB.map Prod.fst).map fun m : ℕ => (m : ℝ) ^ (-((49 : ℝ) / 20))).sum := by
          rw [List.sum_toFinset _ hnd]
      _ ≤ _ := mighty_list_sum_le _ sixMightyTblB hval
  -- the prime factors `> 2000`: comparison with `∑_{k > 2000} 1/k^2 ≤ 1/2000`
  have hlarge : ∑ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ 2000),
      (p : ℝ) ^ (-((49 : ℝ) / 20)) ≤ 33 / 2000000 := by
    have hsub : n.primeFactors.filter (fun p => ¬ p ≤ 2000) ⊆ Finset.Ioc 2000 n := by
      intro p hp
      rw [Finset.mem_filter] at hp
      have hpd := Nat.dvd_of_mem_primeFactors hp.1
      exact Finset.mem_Ioc.mpr ⟨by omega, Nat.le_of_dvd hn0 hpd⟩
    have hterm : ∀ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ 2000),
        (p : ℝ) ^ (-((49 : ℝ) / 20)) ≤ 33 / 1000 * ((p : ℝ) ^ 2)⁻¹ := by
      intro p hp
      rw [Finset.mem_filter] at hp
      have h2000 : (2000 : ℝ) ≤ p := by exact_mod_cast (by omega : 2000 ≤ p)
      exact sixMighty_rpow_le h2000
    have hsum : ∑ k ∈ Finset.Ioc 2000 n, ((k : ℝ) ^ 2)⁻¹ ≤ 1 / 2000 := by
      rcases le_total 2000 n with h | h
      · have h1 := sum_Ioc_inv_sq_le_sub (α := ℝ) (k := 2000) (n := n) (by norm_num) h
        have hn' : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
        have e : ((2000 : ℕ) : ℝ)⁻¹ = 1 / 2000 := by norm_num
        rw [e] at h1
        linarith
      · rw [Finset.Ioc_eq_empty_of_le h, Finset.sum_empty]
        norm_num
    calc ∑ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ 2000), (p : ℝ) ^ (-((49 : ℝ) / 20))
        ≤ ∑ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ 2000), 33 / 1000 * ((p : ℝ) ^ 2)⁻¹ :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ k ∈ Finset.Ioc 2000 n, 33 / 1000 * ((k : ℝ) ^ 2)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => by positivity
      _ = 33 / 1000 * ∑ k ∈ Finset.Ioc 2000 n, ((k : ℝ) ^ 2)⁻¹ := by rw [Finset.mul_sum]
      _ ≤ 33 / 2000000 := by linarith
  rw [← Finset.sum_filter_add_sum_filter_not n.primeFactors (fun p => p ≤ 2000), mul_add]
  have h10 : (10 : ℝ) ^ 10 * ∑ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ 2000),
      (p : ℝ) ^ (-((49 : ℝ) / 20)) ≤ (10 : ℝ) ^ 10 * (33 / 2000000) :=
    mul_le_mul_of_nonneg_left hlarge (by positivity)
  have e : (10 : ℝ) ^ 10 * (33 / 2000000) = 165000 := by norm_num
  linarith

/-- `7^(-r) ≤ 1/100` for `r ≥ 49/20`. -/
theorem sixMighty_seven_rpow_le {r : ℝ} (hr : 49 / 20 ≤ r) : (7 : ℝ) ^ (-r) ≤ 1 / 100 := by
  obtain ⟨⟨-, hL7hi⟩, -, -, -⟩ := sixMightyTblB_val
  have hL : (sixMightyL7 : ℝ) = 85017788 := by norm_num [sixMightyL7]
  have hc1 : (7 : ℝ) ^ (-r) ≤ (7 : ℝ) ^ (-((49 : ℝ) / 20)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h1 : (10 : ℝ) ^ 10 * (7 : ℝ) ^ (-r) ≤ (sixMightyL7 : ℝ) + 1 :=
    (mul_le_mul_of_nonneg_left hc1 (by positivity)).trans hL7hi
  rw [hL] at h1
  linarith

/-- For `r ≥ 49/20` and every 7-rough number `n`: `∑_{p ∣ n} p^(-r) ≤ (49/50) * 7^(-r)`. -/
theorem sixMighty_sum_rpow_le {r : ℝ} (hr : 49 / 20 ≤ r) {n : ℕ} (hn : Rough 7 n) :
    ∑ p ∈ n.primeFactors, (p : ℝ) ^ (-r) ≤ (7 : ℝ) ^ (-r) * (49 / 50) := by
  obtain ⟨⟨hL7lo, -⟩, -, -, -⟩ := sixMightyTblB_val
  have h7 : (0 : ℝ) < 7 := by norm_num
  have hc0 : 0 < (7 : ℝ) ^ (-r) := Real.rpow_pos_of_pos h7 _
  have hK0 : 0 < (7 : ℝ) ^ ((49 : ℝ) / 20) := Real.rpow_pos_of_pos h7 _
  have hL0 : (0 : ℝ) < sixMightyL7 := by norm_num [sixMightyL7]
  -- `7^(49/20) * L_7 ≤ 10^10`
  have hKL : (7 : ℝ) ^ ((49 : ℝ) / 20) * (sixMightyL7 : ℝ) ≤ (10 : ℝ) ^ 10 := by
    have h1 : (7 : ℝ) ^ ((49 : ℝ) / 20) * (7 : ℝ) ^ (-((49 : ℝ) / 20)) = 1 := by
      rw [← Real.rpow_add h7, add_neg_cancel, Real.rpow_zero]
    calc (7 : ℝ) ^ ((49 : ℝ) / 20) * (sixMightyL7 : ℝ)
        ≤ (7 : ℝ) ^ ((49 : ℝ) / 20) * ((10 : ℝ) ^ 10 * (7 : ℝ) ^ (-((49 : ℝ) / 20))) :=
          mul_le_mul_of_nonneg_left hL7lo hK0.le
      _ = (10 : ℝ) ^ 10 * ((7 : ℝ) ^ ((49 : ℝ) / 20) * (7 : ℝ) ^ (-((49 : ℝ) / 20))) := by ring
      _ = (10 : ℝ) ^ 10 := by rw [h1, mul_one]
  -- the kernel-checked numeric inequality
  have hnum : (((sixMightyTblB.map fun x => x.2 + 1).sum : ℕ) : ℝ) + 165000 ≤
      49 / 50 * (sixMightyL7 : ℝ) := by
    have h' : (50 : ℝ) * ((((sixMightyTblB.map fun x => x.2 + 1).sum : ℕ) : ℝ) + 165000) ≤
        49 * (sixMightyL7 : ℝ) := by exact_mod_cast sixMightyTblB_sum
    linarith
  have hsum := sixMighty_sum_le hn
  have hS0 : 0 ≤ ∑ p ∈ n.primeFactors, (p : ℝ) ^ (-((49 : ℝ) / 20)) :=
    Finset.sum_nonneg fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _
  -- `7^(49/20) * ∑_{p ∣ n} p^(-49/20) ≤ 49/50`
  have h2 : (7 : ℝ) ^ ((49 : ℝ) / 20) * ∑ p ∈ n.primeFactors, (p : ℝ) ^ (-((49 : ℝ) / 20)) ≤
      49 / 50 := by
    have h3 : ((7 : ℝ) ^ ((49 : ℝ) / 20) * ∑ p ∈ n.primeFactors, (p : ℝ) ^ (-((49 : ℝ) / 20))) *
        (sixMightyL7 : ℝ) ≤ 49 / 50 * (sixMightyL7 : ℝ) := by
      calc ((7 : ℝ) ^ ((49 : ℝ) / 20) * ∑ p ∈ n.primeFactors, (p : ℝ) ^ (-((49 : ℝ) / 20))) *
            (sixMightyL7 : ℝ)
          = ((7 : ℝ) ^ ((49 : ℝ) / 20) * (sixMightyL7 : ℝ)) *
            ∑ p ∈ n.primeFactors, (p : ℝ) ^ (-((49 : ℝ) / 20)) := by ring
        _ ≤ (10 : ℝ) ^ 10 * ∑ p ∈ n.primeFactors, (p : ℝ) ^ (-((49 : ℝ) / 20)) :=
            mul_le_mul_of_nonneg_right hKL hS0
        _ ≤ 49 / 50 * (sixMightyL7 : ℝ) := hsum.trans hnum
    exact le_of_mul_le_mul_right h3 hL0
  -- termwise comparison of the exponents `r` and `49/20`
  have hterm : ∀ p ∈ n.primeFactors, (p : ℝ) ^ (-r) ≤
      (7 : ℝ) ^ (-r) * ((7 : ℝ) ^ ((49 : ℝ) / 20) * (p : ℝ) ^ (-((49 : ℝ) / 20))) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have h7p : (7 : ℝ) ≤ p := by exact_mod_cast (hn.2 p hpp hpd).le
    exact sixMighty_rpow_neg_le hr h7p
  calc ∑ p ∈ n.primeFactors, (p : ℝ) ^ (-r)
      ≤ ∑ p ∈ n.primeFactors,
          (7 : ℝ) ^ (-r) * ((7 : ℝ) ^ ((49 : ℝ) / 20) * (p : ℝ) ^ (-((49 : ℝ) / 20))) :=
        Finset.sum_le_sum hterm
    _ = (7 : ℝ) ^ (-r) *
          ((7 : ℝ) ^ ((49 : ℝ) / 20) * ∑ p ∈ n.primeFactors, (p : ℝ) ^ (-((49 : ℝ) / 20))) := by
        rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ (7 : ℝ) ^ (-r) * (49 / 50) := mul_le_mul_of_nonneg_left h2 hc0.le

/-- For `r ≥ 49/20`: `T_7 ≤ 1 / (1 - (49/50) * 7^(-r))`. -/
theorem sixMighty_tail_le {r : ℝ} (hr : 49 / 20 ≤ r) :
    tail (unitarySigma (-r)) 7 ≤ 1 / (1 - (7 : ℝ) ^ (-r) * (49 / 50)) := by
  have hr0 : (0 : ℝ) < r := by linarith
  have hc0 : 0 < (7 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  have hc2 := sixMighty_seven_rpow_le hr
  refine tail_le_of_forall fun n hn => ?_
  calc unitarySigma (-r) n ≤ Real.exp (∑ p ∈ n.primeFactors, (p : ℝ) ^ (-r)) :=
        usig_le_exp_sum hr0 hn.1
    _ ≤ Real.exp ((7 : ℝ) ^ (-r) * (49 / 50)) :=
        Real.exp_le_exp.mpr (sixMighty_sum_rpow_le hr hn)
    _ ≤ 1 / (1 - (7 : ℝ) ^ (-r) * (49 / 50)) :=
        Real.exp_bound_div_one_sub_of_interval (by positivity) (by linarith)

/-- For `r ≥ 49/20` the prime 7 is mighty. -/
theorem seven_mighty {r : ℝ} (hr : 49 / 20 ≤ r) :
    (1 + ((7 : ℝ) ^ (-r)) ^ 2) * tail (unitarySigma (-r)) 7 < 1 + (7 : ℝ) ^ (-r) := by
  have hT := sixMighty_tail_le hr
  have hc2 := sixMighty_seven_rpow_le hr
  have hc0 : 0 < (7 : ℝ) ^ (-r) := Real.rpow_pos_of_pos (by norm_num) _
  generalize (7 : ℝ) ^ (-r) = c at hT hc2 hc0 ⊢
  have hpos : 0 < 1 - c * (49 / 50) := by linarith
  calc (1 + c ^ 2) * tail (unitarySigma (-r)) 7
      ≤ (1 + c ^ 2) * (1 / (1 - c * (49 / 50))) := mul_le_mul_of_nonneg_left hT (by positivity)
    _ < 1 + c := by
        -- `1 + c^2 < (1 + c) * (1 - 49 c / 50)` is `99 c^2 < c`
        rw [mul_one_div, div_lt_iff₀ hpos]
        nlinarith [mul_pos hc0 (by linarith : (0 : ℝ) < 1 - 99 * c)]

end DivRanges
