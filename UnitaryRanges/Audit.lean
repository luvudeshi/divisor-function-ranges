/-
Axiom audit.  Run with `lake env lean Audit.lean` after `lake build`.
Every line of the output should read
  '...' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
import UnitaryRanges

open DivRanges

-- main statements
#print axioms Nstar_43_10
#print axioms Nstar_431_100
#print axioms Nstar_95_22
#print axioms Nstar_108_25
#print axioms Nstar_not_monotone
#print axioms Nstar_levelSet_not_ordConnected
#print axioms Cnum_43_10
#print axioms Cnum_431_100
#print axioms Cnum_95_22
#print axioms Cnum_108_25
#print axioms Cnum_not_monotone
#print axioms Cnum_levelSet_not_ordConnected
#print axioms Cnum_levelSet_Ioi_not_ordConnected

-- main intermediate results
#print axioms closure_posRange_eq
#print axioms twenty_primes
#print axioms density
#print axioms sweep_sound
#print axioms count_sound
#print axioms UCert.sound
#print axioms OCert.sound

-- the number 4 is a unitary Zubrilina number
#print axioms Nstar_ne_four
#print axioms Nstar_levelSet_four_eq_empty
#print axioms Nstar_le_three_of_not_mighty
#print axioms five_le_Nstar_of_mighty
#print axioms Nstar_le_three_or_five_le
#print axioms five_not_mighty
#print axioms five_mighty
#print axioms usig_numComponents_le_three
#print axioms usig_five_le_numComponents
#print axioms unitary_five_le_numComponents_of_nonneg
#print axioms unitary_numComponents_eq_one
#print axioms usig_tail_small
#print axioms usig_largeOK_of_chain
#print axioms usig_largeOK_of_sum
#print axioms density_of_table

-- the number 6 is a unitary Zubrilina number; `N*(-r) = 5` between the two thresholds
#print axioms Nstar_ne_six
#print axioms Nstar_levelSet_six_eq_empty
#print axioms Nstar_ne_four_and_ne_six
#print axioms Nstar_le_three
#print axioms five_le_Nstar
#print axioms Nstar_le_five
#print axioms seven_le_Nstar
#print axioms Nstar_eq_five
#print axioms Nstar_eq_five_of_mem_Icc
#print axioms Nstar_levelSet_five_nonempty
#print axioms Nstar_trichotomy
#print axioms Nstar_eq_top_of_nonneg
#print axioms Nstar_eq_one
#print axioms not_mighty_five
#print axioms mighty_five
#print axioms not_mighty_seven
#print axioms mighty_seven
#print axioms Mighty.five_of_seven
#print axioms seven_not_mighty
#print axioms seven_mighty
#print axioms usig_numComponents_le_five
#print axioms usig_seven_le_numComponents
#print axioms unitary_seven_le_numComponents_of_nonneg

-- the number 10 is a unitary Zubrilina number; `N*(-r) ∈ {9, 11}` between the two thresholds
#print axioms Nstar_ne_ten
#print axioms Nstar_levelSet_ten_eq_empty
#print axioms Nstar_ne_four_six_ten
#print axioms Nstar_le_nine
#print axioms eleven_le_Nstar
#print axioms Nstar_le_nine_or_eleven_le
#print axioms Nstar_le_nine_of_le
#print axioms eleven_le_Nstar_of_ge
#print axioms nine_le_Nstar
#print axioms Nstar_le_eleven
#print axioms Nstar_eq_nine
#print axioms Nstar_eq_eleven
#print axioms Nstar_eq_nine_or_eleven
#print axioms Nstar_five_halves
#print axioms Nstar_twentyone_eighths
#print axioms Nstar_levelSet_nine_eleven_nonempty
#print axioms stronglyMighty_iff
#print axioms not_stronglyMighty
#print axioms stronglyMighty
#print axioms StronglyMighty.lt
#print axioms StronglyMighty.mighty_seven
#print axioms ten_not_strong
#print axioms ten_strong
#print axioms ten_seven_strong
#print axioms ten_four_strong
#print axioms ten_tail_five_eq
#print axioms ten_tail_ge
#print axioms ten_tail_le
#print axioms usig_numComponents_le_nine
#print axioms usig_numComponents_le_eleven
#print axioms usig_nine_le_numComponents
#print axioms usig_eleven_le_numComponents

-- large exponents: bounds, decomposition, semicontinuity, jumps
#print axioms SepIn.card_le
#print axioms exists_sepIn_of_le
#print axioms SepIn.image_mul
#print axioms numComponents_image_mul
#print axioms closure_add_le
#print axioms numComponents_biUnion_eq_sum
#print axioms numComponents_closure_image_eq_sum
#print axioms large_step
#print axioms sum_Ioc_rpow_le
#print axioms sum_rpow_le_tailB
#print axioms tailB_lt
#print axioms exists_sep_const
#print axioms unitarySigma_eq_sum_udiv
#print axioms mem_udiv
#print axioms pos_of_mem_udiv
#print axioms mem_udivLe
#print axioms udivLe_mem_powerset
#print axioms one_mem_udiv
#print axioms usig_sep_aux
#print axioms usig_class_sep
#print axioms usig_numComponents_eq_sum
#print axioms one_le_numComponents_of_mem
#print axioms card_le_numComponents_of_injOn
#print axioms pow_factorization_mem_udiv
#print axioms factorization_eq_of_pow_mem_udiv
#print axioms udivLe_injOn_divisors_lcmUpto
#print axioms card_divisors_lcmUpto_le_Nstar
#print axioms card_divisors_lcmUpto
#print axioms two_pow_primeCounting_le_card
#print axioms two_pow_primeCounting_le_Nstar
#print axioms le_Nstar_of_two_pow
#print axioms exists_pos_forall_le
#print axioms numComponents_closure_image_lsc
#print axioms summable_zetaR
#print axioms zetaR_continuousAt
#print axioms usig_sub_le_zetaR
#print axioms usig_uniform_close
#print axioms usig_numComponents_lsc
#print axioms Nstar_lsc
#print axioms sqrt_real_main_inequality
#print axioms sqrt_main_inequality
#print axioms sqrt_lt_card_primes
#print axioms usig_largeOK_of_large
#print axioms numComponents_biUnion_Icc_le
#print axioms flatR_length
#print axioms uOptsR_length
#print axioms Nstar_le_prod_clog
#print axioms Nstar_lt_top
#print axioms exists_Nstar_eq
#print axioms mem_udiv_mul
#print axioms mem_udiv_prime_pow
#print axioms mem_oddCore
#print axioms ne_zero_of_udivLe_eq
#print axioms class_two_pow_eq
#print axioms closure_image_mul
#print axioms numComponents_class_two_pow
#print axioms Nstar_eq_mul_add
#print axioms coreCount_le_Nstar
#print axioms coreCount_lsc
#print axioms classCount_lsc
#print axioms le_coreCount
#print axioms Nstar_lowerSemicontinuous
#print axioms Nstar_jump
#print axioms infinite_zubrilina_of_bounded_decrease
#print axioms infinite_zubrilina_or_unbounded_decrease
