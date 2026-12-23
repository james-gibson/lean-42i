import FortyTwoI.WobbleChain

namespace FortyTwoI.CheckWobbleChain

/-- One receipt for the wobble-chain layer: every checked theorem is used
    here, so a single axiom inspection covers the file. -/
theorem wobble_chain_receipt : True := by
  have _ := @FortyTwoI.mirror_collapse_iff_zero_wobble
  have _ := @FortyTwoI.mirror_norm_eq_two_wobble
  have _ := @FortyTwoI.gaussian_two_ramification
  have _ := @FortyTwoI.PrimorialRecurrence.sigma_mul_fresh_prime
  have _ := @FortyTwoI.PrimorialRecurrence.abundance_mul_fresh_prime
  have _ := @FortyTwoI.PrimorialRecurrence.survivor_mul_fresh_prime
  have _ := @FortyTwoI.PrimorialRecurrence.sigma_prime
  have _ := @FortyTwoI.PrimorialRecurrence.abundance_prime
  have _ := @FortyTwoI.PrimorialRecurrence.survivor_prime
  have _ := @FortyTwoI.PrimorialRecurrence.euler_pair
  have _ := @FortyTwoI.PrimorialRecurrence.abundance_two_mul_survivor_three
  have _ := @FortyTwoI.PrimorialRecurrence.prime_pair_unique
  have _ := @FortyTwoI.PrimorialRecurrence.twin_pair_value
  have _ := @FortyTwoI.PrimorialRecurrence.twin_pair_above_one
  have _ := @FortyTwoI.PrimorialRecurrence.twin_11_13
  have _ := @FortyTwoI.PrimorialRecurrence.twin_41_43
  have _ := @FortyTwoI.PrimorialRecurrence.survivor_eq_prod
  have _ := @FortyTwoI.PrimorialRecurrence.survivor_radical
  have _ := @FortyTwoI.PrimorialRecurrence.one_div_radical_le_survivor
  have _ := @FortyTwoI.PrimorialRecurrence.radical_prime
  have _ := @FortyTwoI.PrimorialRecurrence.radical_mul_of_coprime
  have _ := @FortyTwoI.PrimorialRecurrence.radical_eq_self_of_prime_triple
  have _ := @FortyTwoI.PrimorialRecurrence.abc_trivial_of_prime_triple
  have _ := @FortyTwoI.PrimorialRecurrence.not_radical_lt_of_prime_triple
  have _ := @FortyTwoI.PrimorialRecurrence.le_mul_rpow_mono
  have _ := @FortyTwoI.PrimorialRecurrence.abc_trivial_of_prime_triple_two
  have _ := @FortyTwoI.PrimorialRecurrence.abc_null_branch_fails
  have _ := @FortyTwoI.PrimorialRecurrence.radical_72
  have _ := @FortyTwoI.PrimorialRecurrence.not_le_radical_one_eight_nine
  have _ := @FortyTwoI.PrimorialRecurrence.ABCConjecture_implies_noOne
  have _ := @FortyTwoI.PrimorialRecurrence.rad_pow_dvd
  have _ := @FortyTwoI.PrimorialRecurrence.exponent_bound_of_abc
  have _ := @FortyTwoI.PrimorialRecurrence.fermat_exponent_bound_of_abc
  have _ := @FortyTwoI.PrimorialRecurrence.one_only_dvd_self
  have _ := @FortyTwoI.PrimorialRecurrence.not_prime_one
  have _ := @FortyTwoI.PrimorialRecurrence.complex_two_factorization
  have _ := @FortyTwoI.PrimorialRecurrence.complex_two_not_prime
  have _ := @FortyTwoI.PrimorialRecurrence.gaussian_two_not_prime
  have _ := @FortyTwoI.PrimorialRecurrence.five_prime_nat
  have _ := @FortyTwoI.PrimorialRecurrence.five_not_prime_gaussian
  have _ := @FortyTwoI.PrimorialRecurrence.five_gaussian_factorization
  have _ := @FortyTwoI.PrimorialRecurrence.three_prime_gaussian
  have _ := @FortyTwoI.PrimorialRecurrence.int_isUnit_iff
  have _ := @FortyTwoI.PrimorialRecurrence.gaussian_units_include_i
  have _ := @FortyTwoI.PrimorialRecurrence.complex_isUnit_iff
  have _ := @FortyTwoI.PrimorialRecurrence.isUnit_pi
  have _ := @FortyTwoI.PrimorialRecurrence.beal_prime_parity
  have _ := @FortyTwoI.PrimorialRecurrence.beal_iff_gcd_gt_one
  have _ := @FortyTwoI.PrimorialRecurrence.pythagorean_example
  have _ := @FortyTwoI.PrimorialRecurrence.pythagorean_on_circle
  have _ := @FortyTwoI.PrimorialRecurrence.circle_from_angle
  have _ := @FortyTwoI.PrimorialRecurrence.pythagorean_family
  have _ := @FortyTwoI.PrimorialRecurrence.no_solution_four
  have _ := @FortyTwoI.PrimorialRecurrence.flt_of_dvd
  have _ := @FortyTwoI.PrimorialRecurrence.flt_of_four_dvd
  have _ := @FortyTwoI.PrimorialRecurrence.two_mul_sq_not_sq
  have _ := @FortyTwoI.PrimorialRecurrence.sum_cubes_factor
  have _ := @FortyTwoI.PrimorialRecurrence.cube_mod_nine
  have _ := @FortyTwoI.PrimorialRecurrence.fermat_three_three_dvd
  have _ := @FortyTwoI.PrimorialRecurrence.add_dvd_of_odd_pow
  have _ := @FortyTwoI.PrimorialRecurrence.add_dvd_of_fermat
  have _ := @FortyTwoI.PrimorialRecurrence.flt_of_prime_cases
  have _ := @FortyTwoI.PrimorialRecurrence.solution_has_zero
  have _ := @FortyTwoI.PrimorialRecurrence.flt_of_beal
  have _ := @FortyTwoI.PrimorialRecurrence.complex_units_transitive
  have _ := @FortyTwoI.PrimorialRecurrence.card_even_range
  have _ := @FortyTwoI.PrimorialRecurrence.top_even_and_odd
  have _ := @FortyTwoI.PrimorialRecurrence.top_pm_one
  have _ := @FortyTwoI.PrimorialRecurrence.no_strict_pred_top
  have _ := @FortyTwoI.PrimorialRecurrence.top_inv_eq_zero
  have _ := @FortyTwoI.PrimorialRecurrence.inv_swaps_zero_top
  have _ := @FortyTwoI.PrimorialRecurrence.abundance_primorial
  have _ := @FortyTwoI.PrimorialRecurrence.survivor_primorial
  have _ := @FortyTwoI.PrimorialRecurrence.abundance_mul_survivor_eq_invZeta2
  have _ := @FortyTwoI.PrimorialRecurrence.primorial_initial_chain_values
  have _ := @FortyTwoI.PrimorialRecurrence.invZeta2Product_reverse
  have _ := @FortyTwoI.PrimorialRecurrence.residualGap_reverse
  have _ := @FortyTwoI.PrimorialRecurrence.residualGap_append
  have _ := @FortyTwoI.PrimorialRecurrence.residualGap_append_lt
  have _ := @FortyTwoI.PrimorialRecurrence.residualGap_append_le
  have _ := @FortyTwoI.PrimorialRecurrence.milestonePairs_invariant
  have _ := @FortyTwoI.PrimorialRecurrence.exp_seven_gt_541
  have _ := @FortyTwoI.PrimorialRecurrence.log_541_lt_seven
  have _ := @FortyTwoI.PrimorialRecurrence.milestone_pos_core
  have _ := @FortyTwoI.PrimorialRecurrence.milestone_ratio_core
  have _ := @FortyTwoI.PrimorialRecurrence.milestone_prime_bounds
  have _ := @FortyTwoI.PrimorialRecurrence.residualGap_milestone_of_core
  have _ := @FortyTwoI.PrimorialRecurrence.residualGap_milestone_audit
  have _ := @FortyTwoI.PrimorialRecurrence.invZeta2Product_append_prime_lt
  have _ := @FortyTwoI.PrimorialRecurrence.inv_riemannZeta_two
  have _ := @FortyTwoI.PrimorialRecurrence.hasProd_primes_inv_sq_complex
  have _ := @FortyTwoI.PrimorialRecurrence.tprod_primes_inv_sq
  have _ := @FortyTwoI.PrimorialRecurrence.rpow_neg_two
  have _ := @FortyTwoI.PrimorialRecurrence.ofReal_factor
  have _ := @FortyTwoI.PrimorialRecurrence.tendsto_ofReal_iff ℕ
  have _ := @FortyTwoI.PrimorialRecurrence.hasProd_ofReal ℕ
  have _ := @FortyTwoI.PrimorialRecurrence.hasProd_primes_inv_sq_real
  have _ := @FortyTwoI.PrimorialRecurrence.hasProd_primes_inv_sq_real'
  have _ := @FortyTwoI.PrimorialRecurrence.tprod_primes_inv_sq_real
  have _ := @FortyTwoI.PrimorialRecurrence.invZeta2Product_cast_eq
  have _ := @FortyTwoI.PrimorialRecurrence.invZeta2Product_eq_prod_finset
  have _ := @FortyTwoI.PrimorialRecurrence.primes_prod_tendsto
  have _ := @FortyTwoI.PrimorialRecurrence.invZeta2Product_tendsto
  have _ := @FortyTwoI.PrimorialRecurrence.first100Primes_prime
  have _ := @FortyTwoI.PrimorialRecurrence.first100Primes_get_bounds
  have _ := @FortyTwoI.PrimorialRecurrence.invZeta2Product_append_le
  have _ := @FortyTwoI.PrimorialRecurrence.invZeta2Product_take_anti
  have _ := @FortyTwoI.PrimorialRecurrence.residualBoundedByPNT_first100Primes
  have _ := @FortyTwoI.PrimorialRecurrence.bucket_core
  have _ := @FortyTwoI.PrimorialRecurrence.first100Primes_mono
  have _ := @FortyTwoI.PrimorialRecurrence.residualBoundedByPNT_four
  have _ := @FortyTwoI.Perron.sum_Icc_eq_psi
  have _ := @FortyTwoI.Perron.psi_nonneg
  have _ := @FortyTwoI.Perron.perron_vonMangoldt
  have _ := @FortyTwoI.Perron.residue_perron_pole
  have _ := @FortyTwoI.Perron.continuousOn_multiset_sum_inv_sub
  have _ := @FortyTwoI.Perron.rectangle_mem_nhds_of_notMem_border
  have _ := @FortyTwoI.Perron.rectangleIntegral_inv_sub_mul
  have _ := @FortyTwoI.Perron.rectangleIntegral_multiset_sum_inv_sub_add_mul
  have _ := @FortyTwoI.PrimorialRecurrence.trivialZeroMargin_pos
  have _ := @FortyTwoI.ConjugateWaveClosure.strip_zero_within_margin
  have _ := @FortyTwoI.ConjugateWaveClosure.projected_wave_decomposition_ge
  have _ := @FortyTwoI.ConjugateWaveClosure.wobbleWave_eq_one_iff
  have _ := @FortyTwoI.ConjugateWaveClosure.mirrorEnvelope_eq_one_iff
  have _ := @FortyTwoI.ConjugateWaveClosure.riemann_invariance_42i_of_zero_normalized_wobble
  have _ := @FortyTwoI.Analytic.offLine_spike_eventually_exceeds_vonKoch
  have _ := @FortyTwoI.Analytic.zero_wobble_of_resonance_bounds
  have _ := @FortyTwoI.Analytic.riemann_invariance_42i_of_resonance_bounds
  have _ := @FortyTwoI.Analytic.zero_wobble_iff_vonKoch_of_coherent_resonance
  trivial

end FortyTwoI.CheckWobbleChain

#print axioms FortyTwoI.CheckWobbleChain.wobble_chain_receipt
#check FortyTwoI.PrimorialRecurrence.ABCConjectureNoOne
#check FortyTwoI.Wobble
#check FortyTwoI.mirrorPair
#check FortyTwoI.PrimorialRecurrence.first100Primes
#check FortyTwoI.PrimorialRecurrence.first100PrimesRev
#check FortyTwoI.PrimorialRecurrence.primeMilestonePairs
#check FortyTwoI.PrimorialRecurrence.residualGap
#check FortyTwoI.PrimorialRecurrence.ResidualBoundedByPNT
#check FortyTwoI.PrimorialRecurrence.pntTailScale
#check FortyTwoI.PrimorialRecurrence.ABCConjecture
#check FortyTwoI.RobinBridge.robinCeiling
#check FortyTwoI.ConjugateWaveClosure.defaultMarginVector
#check FortyTwoI.ConjugateWaveClosure.wobbleMargin
#check FortyTwoI.ConjugateWaveClosure.riemann_invariance_42i
#check FortyTwoI.Analytic.PrimeResonanceModel
#check FortyTwoI.Analytic.BoundedCoherentResonance
#check FortyTwoI.Analytic.OffLineResonanceSpike
