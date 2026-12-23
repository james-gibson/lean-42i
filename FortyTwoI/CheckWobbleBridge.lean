import FortyTwoI.WobbleBridge

namespace FortyTwoI.CheckWobbleBridge

/-- One receipt for the bridge layer: every checked theorem is used here, so a
    single axiom inspection covers the file instead of one per declaration. -/
theorem bridge_receipt : True := by
  have _ := @FortyTwoI.ConjugateWaveClosure.tumble_involutive
  have _ := @FortyTwoI.ConjugateWaveClosure.quarterTumble
  have _ := @FortyTwoI.ConjugateWaveClosure.quarterTumble_sq
  have _ := @FortyTwoI.ConjugateWaveClosure.quarterTumble_pow_four
  have _ := @FortyTwoI.ConjugateWaveClosure.quarterTumble_fixed
  have _ := @FortyTwoI.ConjugateWaveClosure.quarterTumble_wobble
  have _ := @FortyTwoI.ConjugateWaveClosure.quarterTumble_not_wobble_preserving
  have _ := @FortyTwoI.ConjugateWaveClosure.quarterTumble_address
  have _ := @FortyTwoI.ConjugateWaveClosure.deriv_abs_sub_half
  have _ := @FortyTwoI.ConjugateWaveClosure.wobble_ofReal
  have _ := @FortyTwoI.ConjugateWaveClosure.wobble_im_invariant
  have _ := @FortyTwoI.ConjugateWaveClosure.deriv_wobble_vertical
  have _ := @FortyTwoI.ConjugateWaveClosure.deriv_wobble_horizontal
  have _ := @FortyTwoI.ConjugateWaveClosure.cos_two_mul_eq_zero_of_cos_eq_sin
  have _ := @FortyTwoI.ConjugateWaveClosure.cos_eq_sin_or_eq_neg_sin_of_cos_two_mul_eq_zero
  have _ := @FortyTwoI.ConjugateWaveClosure.wobble_eq_abs_im_iff
  have _ := @FortyTwoI.ConjugateWaveClosure.kleinTumble_involutive
  have _ := @FortyTwoI.ConjugateWaveClosure.wobble_tumble
  have _ := @FortyTwoI.ConjugateWaveClosure.wobble_kleinTumble
  have _ := @FortyTwoI.WobbleBridge.norm_one_sub_inv_eq_one_iff
  have _ := @FortyTwoI.WobbleBridge.liTerm_re_nonneg
  have _ := @FortyTwoI.WobbleBridge.liTerm_re_nonneg_of_wobble_zero
  have _ := @FortyTwoI.WobbleBridge.liSum_re_nonneg
  have _ := @FortyTwoI.WobbleBridge.liCoeff_re_nonneg
  have _ := @FortyTwoI.WobbleBridge.liPair_one
  have _ := @FortyTwoI.WobbleBridge.summable_liPair_one
  have _ := @FortyTwoI.WobbleBridge.summable_liPair_of_unit
  have _ := @FortyTwoI.WobbleBridge.summable_inv_sq_of_count
  have _ := @FortyTwoI.WobbleBridge.summable_inv_mul_of_count
  have _ := @FortyTwoI.WobbleBridge.liPair_re_nonneg
  have _ := @FortyTwoI.WobbleBridge.liPair_re_odd_neg_two
  have _ := @FortyTwoI.WobbleBridge.liPair_re_even_neg_two
  have _ := @FortyTwoI.WobbleBridge.not_eventually_liPair_re_neg
  have _ := @FortyTwoI.WobbleBridge.frequently_liPair_re_neg
  have _ := @FortyTwoI.WobbleBridge.frequently_cos_nat_mul_ge
  have _ := @FortyTwoI.WobbleBridge.frequently_liPair_re_neg_of_norm_ne_one
  have _ := @FortyTwoI.WobbleBridge.liTerm_ofReal
  have _ := @FortyTwoI.WobbleBridge.cast_two_mul
  have _ := @FortyTwoI.WobbleBridge.cast_one_add_two_mul
  have _ := @FortyTwoI.WobbleBridge.liTerm_pair_trivial
  have _ := @FortyTwoI.WobbleBridge.two_sub_pow_sub_inv_pow_nonpos
  have _ := @FortyTwoI.WobbleBridge.liTerm_pair_trivial_re_nonpos
  have _ := @FortyTwoI.WobbleBridge.auxPairLiTerm
  have _ := @FortyTwoI.WobbleBridge.auxPairLiCoeff
  have _ := @FortyTwoI.WobbleBridge.auxPairLiTerm_re_nonpos
  have _ := @FortyTwoI.WobbleBridge.auxPairLiCoeff_re_nonpos
  have _ := @FortyTwoI.WobbleBridge.trivialLi_sum_re_nonpos
  have _ := @FortyTwoI.WobbleBridge.trivialZeroPair_tumble
  have _ := @FortyTwoI.WobbleBridge.two_sub_pow_sub_inv_pow_neg
  have _ := @FortyTwoI.WobbleBridge.auxPairLiTerm_im
  have _ := @FortyTwoI.WobbleBridge.auxPairLiTerm_re_neg
  have _ := @FortyTwoI.WobbleBridge.geom_pow_sub_one_le
  have _ := @FortyTwoI.WobbleBridge.two_sub_pow_sub_inv_pow_abs_le
  have _ := @FortyTwoI.WobbleBridge.abs_two_sub_pow_sub_inv_pow_le_one
  have _ := @FortyTwoI.WobbleBridge.summable_one_div_succ_sq
  have _ := @FortyTwoI.WobbleBridge.summable_auxPairLiTerm
  have _ := @FortyTwoI.WobbleBridge.sum_divisor_le_of_growth
  have _ := @FortyTwoI.WobbleBridge.sum_divisor_le_of_growth'
  have _ := @FortyTwoI.WobbleBridge.completedRiemannZeta₀_zero_ne
  have _ := @FortyTwoI.WobbleBridge.norm_Gamma_le_Gamma_re
  have _ := @FortyTwoI.WobbleBridge.factorial_le_pow_self
  have _ := @FortyTwoI.WobbleBridge.Gamma_le_self_pow
  have _ := @FortyTwoI.WobbleBridge.norm_riemannZeta_le_tsum
  have _ := @FortyTwoI.WobbleBridge.norm_riemannZeta_le_two
  have _ := @FortyTwoI.WobbleBridge.norm_completedRiemannZeta₀_le_on_re_three
  have _ := @FortyTwoI.WobbleBridge.norm_completedRiemannZeta₀_le_on_re_neg_two
  have _ := @FortyTwoI.WobbleBridge.norm_completedRiemannZeta₀_le_on_strip
  have _ := @FortyTwoI.WobbleBridge.Gamma_re_le_sqrt_pi
  have _ := @FortyTwoI.WobbleBridge.norm_Gamma_le_sqrt_pi
  have _ := @FortyTwoI.WobbleBridge.exists_norm_Gamma_bounds
  have _ := @FortyTwoI.WobbleBridge.norm_cos_le_exp_im
  have _ := @FortyTwoI.WobbleBridge.exists_norm_riemannZeta_le_on_re_neg_one
  have _ := @FortyTwoI.WobbleBridge.exists_norm_riemannZeta_le_on_re_le_neg_one
  have _ := @FortyTwoI.WobbleBridge.exists_norm_riemannZeta_le_on_disc
  have _ := @FortyTwoI.WobbleBridge.pi_cpow_ne_zero
  have _ := @FortyTwoI.WobbleBridge.zen_den_ne
  have _ := @FortyTwoI.WobbleBridge.zetaSubMul
  have _ := @FortyTwoI.WobbleBridge.zetaSubMul_eq
  have _ := @FortyTwoI.WobbleBridge.differentiableAt_zetaSubMul
  have _ := @FortyTwoI.WobbleBridge.stripG
  have _ := @FortyTwoI.WobbleBridge.norm_stripG_le_on_re_two
  have _ := @FortyTwoI.WobbleBridge.exists_norm_stripG_le_on_re_neg_one
  have _ := @FortyTwoI.WobbleBridge.norm_riemannZeta_le_of_stripG
  have _ := @FortyTwoI.WobbleBridge.exists_stripG_growth
  have _ := @FortyTwoI.WobbleBridge.exists_norm_stripG_le_on_closed_strip
  have _ := @FortyTwoI.WobbleBridge.exists_norm_riemannZeta_le_on_strip
  have _ := @FortyTwoI.WobbleBridge.norm_riemannZeta_ge_on_re_two
  have _ := @FortyTwoI.WobbleBridge.exists_norm_logDeriv_le_of_sep
  have _ := @FortyTwoI.WobbleBridge.exists_local_zero_count_shifted
  have _ := @FortyTwoI.WobbleBridge.exists_local_zero_count
  have _ := @FortyTwoI.WobbleBridge.exists_local_zero_count_seven_halves
  have _ := @FortyTwoI.WobbleBridge.exists_local_zero_count_six
  have _ := @FortyTwoI.WobbleBridge.nontrivialZero_of_zero_im_ne
  have _ := @FortyTwoI.WobbleBridge.exists_height_separated
  have _ := @FortyTwoI.WobbleBridge.exists_norm_logDeriv_le_on_segment
  have _ := @FortyTwoI.WobbleBridge.norm_logDeriv_riemannZeta_conj
  have _ := @FortyTwoI.WobbleBridge.norm_logDeriv_riemannZeta_le_vonMangoldt_sum
  have _ := @FortyTwoI.WobbleBridge.norm_term_vonMangoldt
  have _ := @FortyTwoI.WobbleBridge.vonMangoldt_sum_eq_norm_logDeriv
  have _ := @FortyTwoI.WobbleBridge.exists_norm_logDeriv_le_on_Ioc_one_two_real
  have _ := @FortyTwoI.WobbleBridge.exists_norm_logDeriv_le_on_Ioc_one_two
  have _ := @FortyTwoI.WobbleBridge.exists_norm_logDeriv_le_of_sep_norm
  have _ := @FortyTwoI.WobbleBridge.exists_norm_logDeriv_le_on_re_neg_one
  have _ := @FortyTwoI.WobbleBridge.exists_norm_logDeriv_le_on_re_neg_one_of_abs_im_le
  have _ := @FortyTwoI.WobbleBridge.norm_intervalIntegral_logDeriv_mul_cpow_div_le
  have _ := @FortyTwoI.WobbleBridge.exists_norm_horizontalIntegral_le
  have _ := @FortyTwoI.WobbleBridge.norm_perronIntegral_vonMangoldt_sub_sum_le
  have _ := @FortyTwoI.WobbleBridge.perron_error_sum_le
  have _ := @FortyTwoI.WobbleBridge.exists_pos_alternating_limit
  have _ := @FortyTwoI.WobbleBridge.etaPairTerm
  have _ := @FortyTwoI.WobbleBridge.etaPairSeries
  have _ := @FortyTwoI.WobbleBridge.norm_cpow_sub_cpow_succ_le
  have _ := @FortyTwoI.WobbleBridge.norm_etaPairTerm_le
  have _ := @FortyTwoI.WobbleBridge.summable_odd_nat_rpow
  have _ := @FortyTwoI.WobbleBridge.summable_etaPairTerm
  have _ := @FortyTwoI.WobbleBridge.differentiableAt_etaPairTerm
  have _ := @FortyTwoI.WobbleBridge.differentiableAt_etaPairSeries
  have _ := @FortyTwoI.WobbleBridge.differentiableOn_etaPairSeries
  have _ := @FortyTwoI.WobbleBridge.tsum_cpow_add_one_eq_riemannZeta
  have _ := @FortyTwoI.WobbleBridge.summable_cpow_add_one
  have _ := @FortyTwoI.WobbleBridge.etaPairSeries_eq_zeta
  have _ := @FortyTwoI.WobbleBridge.etaPairSeries_eq_zeta_of_pos
  have _ := @FortyTwoI.WobbleBridge.etaPairSeries_ofReal_ne_zero
  have _ := @FortyTwoI.WobbleBridge.riemannZeta_ne_zero_of_mem_Ioo
  have _ := @FortyTwoI.WobbleBridge.NontrivialZero.im_ne_zero
  have _ := @FortyTwoI.WobbleBridge.reflect_half
  have _ := @FortyTwoI.WobbleBridge.reflect_eq_self_iff
  have _ := @FortyTwoI.WobbleBridge.kleinOrbit_half
  have _ := @FortyTwoI.WobbleBridge.ordinalState_half
  have _ := @FortyTwoI.WobbleBridge.riemannZeta_ne_zero_at_half
  have _ := @FortyTwoI.WobbleBridge.rectangleRadius
  have _ := @FortyTwoI.WobbleBridge.norm_le_rectangleRadius
  have _ := @FortyTwoI.WobbleBridge.nearZeros
  have _ := @FortyTwoI.WobbleBridge.mem_nearZeros
  have _ := @FortyTwoI.WobbleBridge.rectangleRadius_pos
  have _ := @FortyTwoI.WobbleBridge.mem_ball_rectangleRadius_add_one
  have _ := @FortyTwoI.WobbleBridge.differentiableOn_tsum_riemannXi_far
  have _ := @FortyTwoI.WobbleBridge.tsum_riemannXi_eq_finset_add_far
  have _ := @FortyTwoI.WobbleBridge.differentiableOn_tsum_riemannXi_far_rectangle
  have _ := @FortyTwoI.WobbleBridge.differentiableOn_sum_nearZeros_not_mem_rectangle
  have _ := @FortyTwoI.WobbleBridge.multiset_map_sum_eq_finset_sum
  have _ := @FortyTwoI.WobbleBridge.neg_div_add_inv_div
  have _ := @FortyTwoI.WobbleBridge.neg_logDeriv_riemannZeta_zero
  have _ := @FortyTwoI.WobbleBridge.exists_analyticAt_logDeriv_add_inv_sub
  have _ := @FortyTwoI.WobbleBridge.rectangleIntegral_const_mul
  have _ := @FortyTwoI.WobbleBridge.continuousOn_multiset_sum_smul_inv_sub
  have _ := @FortyTwoI.WobbleBridge.rectangleIntegral_multiset_sum_smul_inv_sub_add_mul
  have _ := @FortyTwoI.WobbleBridge.logDeriv_riemannXi_eq
  have _ := @FortyTwoI.WobbleBridge.logDeriv_completedRiemannZeta_eq
  have _ := @FortyTwoI.WobbleBridge.exists_logDeriv_riemannZeta_eq_polynomial_add_tsum
  have _ := @FortyTwoI.WobbleBridge.analyticAt_perronRemainder_of_ne
  have _ := @FortyTwoI.WobbleBridge.iteratedDeriv_tumble
  have _ := @FortyTwoI.WobbleBridge.iteratedDeriv_even_mirror
  have _ := @FortyTwoI.WobbleBridge.iteratedDeriv_odd_mirror
  have _ := @FortyTwoI.WobbleBridge.heat_flow_mirror_blind_to_arrow
  have _ := @FortyTwoI.WobbleBridge.zero_set_mirror_invariant_of_even_deriv
  have _ := @FortyTwoI.WobbleBridge.iteratedDeriv_polynomial_eval
  have _ := @FortyTwoI.WobbleBridge.iteratedDeriv_polynomial_eq_zero
  have _ := @FortyTwoI.WobbleBridge.heatFlow
  have _ := @FortyTwoI.WobbleBridge.heatFlow_eval
  have _ := @FortyTwoI.WobbleBridge.heatFlow_translates
  have _ := @FortyTwoI.WobbleBridge.coeff_iterate_derivative_eq_zero
  have _ := @FortyTwoI.WobbleBridge.natDegree_iterate_derivative_le
  have _ := @FortyTwoI.WobbleBridge.heatFlow_coeff_natDegree
  have _ := @FortyTwoI.WobbleBridge.heatFlow_natDegree
  have _ := @FortyTwoI.WobbleBridge.apex_range_singleton_iff
  have _ := @FortyTwoI.WobbleBridge.tumble_eq_half_sub
  have _ := @FortyTwoI.ConjugateWaveClosure.tumble_of_neg
  have _ := @FortyTwoI.ConjugateWaveClosure.neg_tumble
  have _ := @FortyTwoI.ConjugateWaveClosure.tumble_of_neg_sub_neg_tumble
  have _ := @FortyTwoI.WobbleBridge.norm_half_add_mul_sub
  have _ := @FortyTwoI.WobbleBridge.sq_norm_sub_half_eq_wobble_sq_add_im_sq
  have _ := @FortyTwoI.WobbleBridge.conj_natCast_cpow
  have _ := @FortyTwoI.WobbleBridge.LSeries_conj
  have _ := @FortyTwoI.WobbleBridge.DirichletCharacter.inv_apply_eq_conj
  have _ := @FortyTwoI.WobbleBridge.LFunction_conj
  have _ := @FortyTwoI.WobbleBridge.nonTrivialLZero_conj
  have _ := @FortyTwoI.WobbleBridge.lZeroPair_conj
  have _ := @FortyTwoI.WobbleBridge.lZeroPair_conj_of_isPrimitive
  have _ := @FortyTwoI.WobbleBridge.MulOrbit
  have _ := @FortyTwoI.WobbleBridge.mulAddress
  have _ := @FortyTwoI.WobbleBridge.mulAddress_inv
  have _ := @FortyTwoI.WobbleBridge.mulAddress_conj
  have _ := @FortyTwoI.WobbleBridge.mulAddress_of_mulOrbit
  have _ := @FortyTwoI.WobbleBridge.mulOrbit_inv_fixed_iff
  have _ := @FortyTwoI.WobbleBridge.mulOrbit_iff_mulAddress_eq
  have _ := @FortyTwoI.WobbleBridge.mulAddress_of_norm_one
  have _ := @FortyTwoI.WobbleBridge.im_sq_of_norm_one
  have _ := @FortyTwoI.WobbleBridge.address_of_norm_one
  have _ := @FortyTwoI.WobbleBridge.additive_address_eq_of_mulAddress_eq
  have _ := @FortyTwoI.WobbleBridge.contractible_orbitSpace
  have _ := @FortyTwoI.WobbleBridge.exists_norm_riemannZeta₀_le_interp
  have _ := @FortyTwoI.WobbleBridge.exists_norm_riemannZeta_le_on_critical_line
  have _ := @FortyTwoI.WobbleBridge.cpow_add_two_pi_I_div_log
  have _ := @FortyTwoI.WobbleBridge.cpow_add_pi_I_div_log
  have _ := @FortyTwoI.WobbleBridge.cpow_add_nat_mul_pi_I_div_log
  have _ := @FortyTwoI.WobbleBridge.cpow_half_turn_sq_eq
  have _ := @FortyTwoI.WobbleBridge.half_turn_alignment_witness
  have _ := @FortyTwoI.WobbleBridge.exists_norm_riemannZeta₀_le_interp_of_le
  have _ := @FortyTwoI.WobbleBridge.exists_norm_riemannZeta_le_on_critical_line_of_edges
  have _ := @FortyTwoI.WobbleBridge.NonTrivialLZero
  have _ := @FortyTwoI.WobbleBridge.GRH
  have _ := @FortyTwoI.WobbleBridge.gammaFactor_ne_zero_of_re
  have _ := @FortyTwoI.WobbleBridge.nonTrivialLZero_reflect
  have _ := @FortyTwoI.WobbleBridge.is42iBalanced_lZeroPair_iff
  have _ := @FortyTwoI.WobbleBridge.grh_iff_is42iBalanced
  have _ := @FortyTwoI.WobbleBridge.rh_of_grh
  have _ := @FortyTwoI.WobbleBridge.false_of_frequently_zero
  have _ := @FortyTwoI.WobbleBridge.riemannZeta_not_eventually_zero
  have _ := @FortyTwoI.WobbleBridge.one_le_divisor_closedBall
  have _ := @FortyTwoI.WobbleBridge.exists_nontrivialZero_count_le
  have _ := @FortyTwoI.WobbleBridge.exists_norm_sum_zeroOscillator_le
  have _ := @FortyTwoI.WobbleBridge.exists_norm_sum_zeroOscillator_le_of_im_le
  have _ := @FortyTwoI.WobbleBridge.exists_norm_sum_zeroOscillator_le_of_abs_im_le
  have _ := @FortyTwoI.WobbleBridge.exists_good_height
  have _ := @FortyTwoI.WobbleBridge.riemannXi
  have _ := @FortyTwoI.WobbleBridge.riemannXi_zero
  have _ := @FortyTwoI.WobbleBridge.riemannXi_one
  have _ := @FortyTwoI.WobbleBridge.riemannXi_eq
  have _ := @FortyTwoI.WobbleBridge.differentiable_riemannXi
  have _ := @FortyTwoI.WobbleBridge.completedRiemannZeta₀_ne_zero_of_nontrivialZero
  have _ := @FortyTwoI.WobbleBridge.riemannXi_zero_ne
  have _ := @FortyTwoI.WobbleBridge.exists_riemannXi_growth
  have _ := @FortyTwoI.WobbleBridge.riemannXi_eq_zero_of_nontrivialZero
  have _ := @FortyTwoI.WobbleBridge.riemannXi_divisor_le
  have _ := @FortyTwoI.WobbleBridge.exists_height_avoiding_border
  have _ := @FortyTwoI.WobbleBridge.exists_analyticAt_logDeriv_sub
  have _ := @FortyTwoI.WobbleBridge.false_of_frequently_zero_xi
  have _ := @FortyTwoI.WobbleBridge.one_le_divisor_riemannXi_closedBall
  have _ := @FortyTwoI.WobbleBridge.exists_nontrivialZero_card_le
  have _ := @FortyTwoI.WobbleBridge.zeroOscillator_pair_re_eq
  have _ := @FortyTwoI.WobbleBridge.zeroOscillator_conj_pair
  have _ := @FortyTwoI.WobbleBridge.riemannZeta_sum_eq_eulerProduct
  have _ := @FortyTwoI.WobbleBridge.exp_mul_I_add_int_mul_two_pi
  have _ := @FortyTwoI.WobbleBridge.integral_exp_mul_I
  have _ := @FortyTwoI.WobbleBridge.exists_min_norm_riemannZeta
  have _ := @FortyTwoI.WobbleBridge.zeroCount_le_of_xi_growth
  have _ := @FortyTwoI.WobbleBridge.XiGrowth.rpow_mul_exp_neg_le
  have _ := @FortyTwoI.WobbleBridge.XiGrowth.exists_kernel_bound
  have _ := @FortyTwoI.WobbleBridge.XiGrowth.norm_mellin_f_modif_le
  have _ := @FortyTwoI.WobbleBridge.XiGrowth.norm_completedRiemannZeta₀_le
  have _ := @FortyTwoI.WobbleBridge.XiGrowth.mul_log_ge_neg_one
  have _ := @FortyTwoI.WobbleBridge.XiGrowth.bnd_le_exp_all
  have _ := @FortyTwoI.WobbleBridge.XiGrowth.exists_xi_growth
  have _ := @FortyTwoI.WobbleBridge.XiGrowth.completedRiemannZeta₀_divisor_le
  have _ := @FortyTwoI.WobbleBridge.liPair_norm_le
  have _ := @FortyTwoI.ConjugateWaveClosure.mem_kleinOrbit_signs
  have _ := @FortyTwoI.ConjugateWaveClosure.strip_mem_kleinOrbit
  have _ := @FortyTwoI.ConjugateWaveClosure.kleinOrbit_singleton_iff
  have _ := @FortyTwoI.ConjugateWaveClosure.twinPair_injective
  have _ := @FortyTwoI.ConjugateWaveClosure.twinPair_sum
  have _ := @FortyTwoI.ConjugateWaveClosure.twinPair_range
  have _ := @FortyTwoI.ConjugateWaveClosure.departure_not_orbit_invariant
  have _ := @FortyTwoI.ConjugateWaveClosure.twinPair_swap_ne
  have _ := @FortyTwoI.ConjugateWaveClosure.twinPair_parts
  have _ := @FortyTwoI.ConjugateWaveClosure.twinPair_real_iff
  have _ := @FortyTwoI.ConjugateWaveClosure.twinPair_not_double_null
  have _ := @FortyTwoI.ConjugateWaveClosure.tumble_zero
  have _ := @FortyTwoI.ConjugateWaveClosure.tumble_int
  have _ := @FortyTwoI.ConjugateWaveClosure.tumble_two
  have _ := @FortyTwoI.ConjugateWaveClosure.tumble_neg_one
  have _ := @FortyTwoI.ConjugateWaveClosure.tumble_one
  have _ := @FortyTwoI.ConjugateWaveClosure.wobble_nat_injective
  have _ := @FortyTwoI.ConjugateWaveClosure.wobble_not_multiplicative
  have _ := @FortyTwoI.ConjugateWaveClosure.tumble_fixes_iff
  have _ := @FortyTwoI.ConjugateWaveClosure.tumble_fixed_unique
  have _ := @FortyTwoI.ConjugateWaveClosure.tumble_midpoint
  have _ := @FortyTwoI.ConjugateWaveClosure.dist_zero_eq_dist_one
  have _ := @FortyTwoI.ConjugateWaveClosure.orbit_eq_fiber
  have _ := @FortyTwoI.ConjugateWaveClosure.norm_sub_half_mem_kleinOrbit
  have _ := @FortyTwoI.ConjugateWaveClosure.kleinOrbit_centroid
  have _ := @FortyTwoI.ConjugateWaveClosure.no_invariant_separates_half
  have _ := @FortyTwoI.ConjugateWaveClosure.exists_wobble_abs_im
  have _ := @FortyTwoI.ConjugateWaveClosure.re_ne_half_of_mem_kleinOrbit
  have _ := @FortyTwoI.ConjugateWaveClosure.tumble_eq_half_turn
  have _ := @FortyTwoI.ConjugateWaveClosure.one_eq_exp_two_pi_mul_I
  have _ := @FortyTwoI.ConjugateWaveClosure.quarterTumble_tumble
  have _ := @FortyTwoI.WobbleBridge.nontrivialZeroAboveEquivBelow
  have _ := @FortyTwoI.WobbleBridge.nontrivialZero_nonempty_above_iff_below
  have _ := @FortyTwoI.WobbleBridge.h_pos_iff_re_eq_half
  have _ := @FortyTwoI.WobbleBridge.wobble_lt_half_of_nontrivialZero
  have _ := @FortyTwoI.WobbleBridge.departure_zero
  have _ := @FortyTwoI.WobbleBridge.departure_one
  have _ := @FortyTwoI.WobbleBridge.abs_departure_lt_half_of_nontrivialZero
  have _ := @FortyTwoI.WobbleBridge.sum_departure_eq_zero
  have _ := @FortyTwoI.WobbleBridge.exists_below_and_above_of_not_h_pos
  have _ := @FortyTwoI.WobbleBridge.h_pos_iff_eq_half_add_im
  have _ := @FortyTwoI.WobbleBridge.is42iBalanced_nontrivialZero_iff
  have _ := @FortyTwoI.WobbleBridge.is42iBalanced_iff_subset_half
  have _ := @FortyTwoI.WobbleBridge.wobble_mul_I
  have _ := @FortyTwoI.WobbleBridge.norm_riemannZeta_le_tsum_of_three_halves
  have _ := @FortyTwoI.WobbleBridge.exists_norm_logDeriv_le_on_re_two
  have _ := @FortyTwoI.ConjugateWaveClosure.tumble_comp_self
  have _ := @FortyTwoI.ConjugateWaveClosure.tumble_image_null_set
  have _ := @FortyTwoI.ConjugateWaveClosure.referenceWave_tumble
  have _ := @FortyTwoI.ConjugateWaveClosure.wobbleWave_tumble
  have _ := @FortyTwoI.ConjugateWaveClosure.wobbleWave_eq_one_iff_kleinTumble_fixes
  have _ := @FortyTwoI.ConjugateWaveClosure.mem_kleinOrbit_self
  have _ := @FortyTwoI.ConjugateWaveClosure.wobble_mem_kleinOrbit
  have _ := @FortyTwoI.ConjugateWaveClosure.abs_im_mem_kleinOrbit
  have _ := @FortyTwoI.ConjugateWaveClosure.mem_kleinOrbit_iff
  have _ := @FortyTwoI.ConjugateWaveClosure.wobble_neg_not_invariant
  have _ := @FortyTwoI.ConjugateWaveClosure.abs_im_neg
  have _ := @FortyTwoI.ConjugateWaveClosure.infinite_affineOrbit
  have _ := @FortyTwoI.ConjugateWaveClosure.kleinFold_exact
  have _ := @FortyTwoI.ConjugateWaveClosure.periodic_not_injective
  have _ := @FortyTwoI.ConjugateWaveClosure.periodic_plane_not_injective
  have _ := @FortyTwoI.ConjugateWaveClosure.norm_sub_half_sq
  have _ := @FortyTwoI.ConjugateWaveClosure.orbit_radius_invariant
  have _ := @FortyTwoI.ConjugateWaveClosure.radius_translate_nat
  have _ := @FortyTwoI.ConjugateWaveClosure.radius_of_orbit_translate
  have _ := @FortyTwoI.ConjugateWaveClosure.radius_not_injective
  have _ := @FortyTwoI.ConjugateWaveClosure.kleinOrbit_on_line
  have _ := @FortyTwoI.ConjugateWaveClosure.tunnel_eq_strip
  have _ := @FortyTwoI.ConjugateWaveClosure.cos_angleOfAttack
  have _ := @FortyTwoI.ConjugateWaveClosure.sin_angleOfAttack
  have _ := @FortyTwoI.ConjugateWaveClosure.cos_angleOfAttack_on_line
  have _ := @FortyTwoI.ConjugateWaveClosure.angleOfAttack_on_line_pos
  have _ := @FortyTwoI.ConjugateWaveClosure.angleOfAttack_on_line_neg
  have _ := @FortyTwoI.ConjugateWaveClosure.deriv_angle_on_line_pos
  have _ := @FortyTwoI.ConjugateWaveClosure.deriv_angle_on_line_neg
  have _ := @FortyTwoI.ConjugateWaveClosure.tan_zero_iff
  have _ := @FortyTwoI.ConjugateWaveClosure.angleOfAttack_on_line_odd
  have _ := @FortyTwoI.ConjugateWaveClosure.continuous_address
  have _ := @FortyTwoI.ConjugateWaveClosure.address_mem_quadrant
  have _ := @FortyTwoI.ConjugateWaveClosure.address_surjective
  have _ := @FortyTwoI.ConjugateWaveClosure.tan_angleOfAttack
  have _ := @FortyTwoI.ConjugateWaveClosure.mem_attackCone_iff
  have _ := @FortyTwoI.ConjugateWaveClosure.tan_eq_one_iff
  have _ := @FortyTwoI.ConjugateWaveClosure.attackCone_pi_div_four
  have _ := @FortyTwoI.ConjugateWaveClosure.wobble_eq_abs_im_of_tan_eq_one
  have _ := @FortyTwoI.ConjugateWaveClosure.address_fiber
  have _ := @FortyTwoI.ConjugateWaveClosure.address_on_line
  have _ := @FortyTwoI.ConjugateWaveClosure.affineOrbit_wobble_breaks
  have _ := @FortyTwoI.ConjugateWaveClosure.wobble_zero_on_reference
  have _ := @FortyTwoI.ConjugateWaveClosure.wobble_eq_zero_iff
  have _ := @FortyTwoI.ConjugateWaveClosure.null_set_eq_reference_line
  have _ := @FortyTwoI.ConjugateWaveClosure.null_set_range
  have _ := @FortyTwoI.ConjugateWaveClosure.null_set_unbounded
  have _ := @FortyTwoI.ConjugateWaveClosure.tendsto_line_inv_atTop
  have _ := @FortyTwoI.ConjugateWaveClosure.tendsto_line_inv_atBot
  have _ := @FortyTwoI.ConjugateWaveClosure.null_set_convex
  have _ := @FortyTwoI.ConjugateWaveClosure.null_set_contractible
  have _ := @FortyTwoI.ConjugateWaveClosure.real_mem_null_set_iff
  have _ := @FortyTwoI.ConjugateWaveClosure.imaginary_not_mem_null_set
  have _ := @FortyTwoI.ConjugateWaveClosure.prime_not_mem_null_set
  have _ := @FortyTwoI.ConjugateWaveClosure.null_set_eq_fixed_set
  have _ := @FortyTwoI.ConjugateWaveClosure.null_set_nonempty
  have _ := @FortyTwoI.ConjugateWaveClosure.occupies_nontrivialZero_iff
  have _ := @FortyTwoI.ConjugateWaveClosure.resonanceProjection_eq
  have _ := @FortyTwoI.ConjugateWaveClosure.resonanceProjection_eq_self_iff
  have _ := @FortyTwoI.ConjugateWaveClosure.toyZeroRing_phaseBalanced
  have _ := @FortyTwoI.ConjugateWaveClosure.toyZeroRing_not_occupies
  have _ := @FortyTwoI.ConjugateWaveClosure.toyRing_count_separation
  have _ := @FortyTwoI.ConjugateWaveClosure.phaseBalanced_not_implies_occupies
  have _ := @FortyTwoI.ConjugateWaveClosure.toyRing_count_separation_witness
  have _ := @FortyTwoI.ConjugateWaveClosure.radical_wobble_independent
  have _ := @FortyTwoI.ConjugateWaveClosure.wobble_pos_iff
  have _ := @FortyTwoI.ConjugateWaveClosure.wobble_lt_half_of_strip
  have _ := @FortyTwoI.ConjugateWaveClosure.normalizedWobble_mem_Ico_of_strip
  have _ := @FortyTwoI.ConjugateWaveClosure.defaultMarginVector_parityBase
  have _ := @FortyTwoI.ConjugateWaveClosure.half_le_wobble_nat
  have _ := @FortyTwoI.ConjugateWaveClosure.wobble_zero_and_one
  have _ := @FortyTwoI.ConjugateWaveClosure.norm_cpow_eq
  have _ := @FortyTwoI.ConjugateWaveClosure.magnitude_phase_factorization
  have _ := @FortyTwoI.ConjugateWaveClosure.phase_factor_norm
  have _ := @FortyTwoI.ConjugateWaveClosure.phasor_conjugate_pair
  have _ := @FortyTwoI.ConjugateWaveClosure.norm_exp_mul_I
  have _ := @FortyTwoI.ConjugateWaveClosure.quarterTurn_sq
  have _ := @FortyTwoI.ConjugateWaveClosure.quarterTurn_pow_four
  have _ := @FortyTwoI.ConjugateWaveClosure.quarterTurn_ne_one
  have _ := @FortyTwoI.ConjugateWaveClosure.quarterTurn_eq_I
  have _ := @FortyTwoI.ConjugateWaveClosure.quarterTurn_conj_tumble
  have _ := @FortyTwoI.ConjugateWaveClosure.quarterTurn_conj_tumble_involutive
  have _ := @FortyTwoI.ConjugateWaveClosure.quarterTurn_conj_tumble_fixed
  have _ := @FortyTwoI.ConjugateWaveClosure.wobble_quarterTurn_conj_fixed
  have _ := @FortyTwoI.ConjugateWaveClosure.degreeTurn_pow_360
  have _ := @FortyTwoI.ConjugateWaveClosure.degreeTurn_pow_180
  have _ := @FortyTwoI.ConjugateWaveClosure.degreeTurn_pow_90
  have _ := @FortyTwoI.ConjugateWaveClosure.cubeRootUnity_pow_three
  have _ := @FortyTwoI.ConjugateWaveClosure.degreeTurn_pow_120
  have _ := @FortyTwoI.ConjugateWaveClosure.cubeRootUnity_norm
  have _ := @FortyTwoI.ConjugateWaveClosure.cubeRootUnity_factor
  have _ := @FortyTwoI.ConjugateWaveClosure.cubeRootUnity_re
  have _ := @FortyTwoI.ConjugateWaveClosure.normSq_add_cubeRootUnity
  have _ := @FortyTwoI.ConjugateWaveClosure.coprime_360_of_prime_ge_seven
  have _ := @FortyTwoI.ConjugateWaveClosure.prime_rotation_permutes
  have _ := @FortyTwoI.ConjugateWaveClosure.cayleyHalf_tumble
  have _ := @FortyTwoI.ConjugateWaveClosure.norm_cayleyHalf_eq_one_iff
  have _ := @FortyTwoI.ConjugateWaveClosure.twinPriority_swap
  have _ := @FortyTwoI.ConjugateWaveClosure.twinPriority_of_sum_one
  have _ := @FortyTwoI.ConjugateWaveClosure.abs_twinPriority_eq_two_wobble
  have _ := @FortyTwoI.ConjugateWaveClosure.twinPriority_eq_zero_iff_on_line
  have _ := @FortyTwoI.ConjugateWaveClosure.degreeTurn_pow_45_sq
  have _ := @FortyTwoI.ConjugateWaveClosure.no_four_click_sqrt
  have _ := @FortyTwoI.ConjugateWaveClosure.phase_two_pi_periodic
  have _ := @FortyTwoI.ConjugateWaveClosure.address_tumble
  have _ := @FortyTwoI.ConjugateWaveClosure.address_eq_of_mem
  have _ := @FortyTwoI.ConjugateWaveClosure.wobble_eq_on_address
  have _ := @FortyTwoI.ConjugateWaveClosure.nontrivialZero_tumble
  have _ := @FortyTwoI.ConjugateWaveClosure.nontrivialZero_of_mem_address
  have _ := @FortyTwoI.ConjugateWaveClosure.norm_cpow_eq_sqrt_mul
  have _ := @FortyTwoI.ConjugateWaveClosure.sqrt_lt_norm_cpow_iff
  have _ := @FortyTwoI.WobbleBridge.h_bridge_iff_h_pos
  have _ := @FortyTwoI.WobbleBridge.not_h_bridge_iff_exists_left_charged
  have _ := @FortyTwoI.WobbleBridge.not_h_pos_iff_exists_off_line
  have _ := @FortyTwoI.WobbleBridge.h_bridge_iff_kleinTumble_fixes
  have _ := @FortyTwoI.WobbleBridge.rh_iff_h_pos
  have _ := @FortyTwoI.WobbleBridge.i42_iff_h_pos
  have _ := @FortyTwoI.WobbleBridge.rh_iff_i42
  have _ := @FortyTwoI.WobbleBridge.riemannZeta_one_ne_zero
  have _ := @FortyTwoI.WobbleBridge.riemannZeta_neg_two_mul_nat
  have _ := @FortyTwoI.WobbleBridge.wobble_trivial_zero
  have _ := @FortyTwoI.WobbleBridge.trivial_zero_not_nontrivial
  have _ := @FortyTwoI.WobbleBridge.trivial_zero_normalized
  have _ := @FortyTwoI.WobbleBridge.wobble_normalized_trivial_zero
  have _ := @FortyTwoI.WobbleBridge.trivial_zero_address_set
  have _ := @FortyTwoI.WobbleBridge.hBridgeRequirements_of_h_bridge
  have _ := @FortyTwoI.WobbleBridge.h_bridge_of_requirements
  have _ := @FortyTwoI.WobbleBridge.h_bridge_iff_requirements
  have _ := @FortyTwoI.WobbleBridge.not_h_bridge_of_not_requirements
  have _ := @FortyTwoI.WobbleBridge.not_h_bridge_of_left_charged
  have _ := @FortyTwoI.WobbleBridge.not_h_bridge_of_charged_zero
  have _ := @FortyTwoI.WobbleBridge.not_nontrivialZero_of_wobble_ne_zero
  have _ := @FortyTwoI.WobbleBridge.citation_inversion_requires_converse
  have _ := @FortyTwoI.WobbleBridge.strip_tumble
  have _ := @FortyTwoI.WobbleBridge.h_pos_iff_h_pos_tumble
  have _ := @FortyTwoI.WobbleBridge.nontrivialZero_conj
  have _ := @FortyTwoI.WobbleBridge.time_paired_of_nontrivialZero
  have _ := @FortyTwoI.WobbleBridge.im_sum_cpow_div_eq_zero
  have _ := @FortyTwoI.WobbleBridge.nontrivialZero_kleinTumble
  have _ := @FortyTwoI.WobbleBridge.nontrivialZero_of_mem_kleinOrbit
  have _ := @FortyTwoI.WobbleBridge.nontrivialZero_iff_of_mem_kleinOrbit
  have _ := @FortyTwoI.WobbleBridge.h_pos_of_h_pos_sign
  have _ := @FortyTwoI.WobbleBridge.h_pos_sign_iff_h_pos
  have _ := @FortyTwoI.WobbleBridge.prime_not_nontrivialZero
  have _ := @FortyTwoI.ConjugateWaveClosure.normalizedWobble_eq_iff
  have _ := @FortyTwoI.ConjugateWaveClosure.normalizedWobble_tumble
  have _ := @FortyTwoI.WobbleBridge.prime_rotation_dichotomy
  have _ := @FortyTwoI.WobbleBridge.prime_rotation_collapses_of_dvd
  have _ := @FortyTwoI.WobbleBridge.wobble_eq_analytic
  have _ := @FortyTwoI.WobbleBridge.conjugateWobble_eq_analytic
  have _ := @FortyTwoI.WobbleBridge.margin_capacity_eq
  have _ := @FortyTwoI.WobbleBridge.normalizedWobble_eq
  have _ := @FortyTwoI.WobbleBridge.riemann_invariance_42i_equiv
  have _ := @FortyTwoI.WobbleBridge.shift42_42
  have _ := @FortyTwoI.WobbleBridge.shift42_zero
  have _ := @FortyTwoI.WobbleBridge.shift42_zero_ne
  have _ := @FortyTwoI.WobbleBridge.re_add_imaginary
  have _ := @FortyTwoI.WobbleBridge.re_eq_zero_iff
  have _ := @FortyTwoI.WobbleBridge.eq_real_iff_im_zero
  have _ := @FortyTwoI.WobbleBridge.shift42_bijective
  have _ := @FortyTwoI.WobbleBridge.shift42_one
  have _ := @FortyTwoI.WobbleBridge.shift42_lt_iff
  have _ := @FortyTwoI.WobbleBridge.offset_model_not_equal
  have _ := @FortyTwoI.WobbleBridge.offset_eq_zero_of_eq
  have _ := @FortyTwoI.WobbleBridge.offset_gamma_model_not_equal
  have _ := @FortyTwoI.WobbleBridge.Gamma_half
  have _ := @FortyTwoI.WobbleBridge.conjugate_offsets_force_zero
  have _ := @FortyTwoI.WobbleBridge.eq_of_subset_iff_diff_empty
  have _ := @FortyTwoI.WobbleBridge.collapse_iff_complete_in_P ℕ
  have _ := @FortyTwoI.WobbleBridge.disjoint_P_NPC_of_ne ℕ
  have _ := @FortyTwoI.WobbleBridge.np_three_zone_partition ℕ
  have _ := @FortyTwoI.WobbleBridge.seam_eq_univ_iff ℕ
  have _ := @FortyTwoI.WobbleBridge.seam_of_subset ℕ
  have _ := @FortyTwoI.WobbleBridge.bigO_const_mul
  have _ := @FortyTwoI.WobbleBridge.zero_const_not_invertible
  have _ := @FortyTwoI.WobbleBridge.polyScale_eq
  have _ := @FortyTwoI.WobbleBridge.polyScale_shift
  have _ := @FortyTwoI.WobbleBridge.pi_not_nat
  have _ := @FortyTwoI.WobbleBridge.exp_one_not_nat
  have _ := @FortyTwoI.WobbleBridge.one_lt_pi_rpow_exp
  have _ := @FortyTwoI.WobbleBridge.pi_rpow_exp_ne_zero
  have _ := @FortyTwoI.WobbleBridge.pi_rpow_exp_absorbed
  have _ := @FortyTwoI.WobbleBridge.polyScale_eq_prime
  have _ := @FortyTwoI.WobbleBridge.isBigO_const_mul_right_iff
  have _ := @FortyTwoI.WobbleBridge.nat_succ_is_frame
  have _ := @FortyTwoI.WobbleBridge.nat_zero_not_frame
  have _ := @FortyTwoI.WobbleBridge.nat_frame_iff
  have _ := @FortyTwoI.WobbleBridge.nat_is_one
  have _ := @FortyTwoI.WobbleBridge.isUnit_natCast
  have _ := @FortyTwoI.ConjugateWaveClosure.waves_agree_at_zero_wobble
  have _ := @FortyTwoI.ConjugateWaveClosure.agreement_at_zero_not_eq
  have _ := @FortyTwoI.ConjugateWaveClosure.wobble_add_imaginary
  have _ := @FortyTwoI.ConjugateWaveClosure.turn_signs
  have _ := @FortyTwoI.WobbleBridge.zero_lt_one_lt_fortyTwo
  have _ := @FortyTwoI.WobbleBridge.not_zero_gt_one
  have _ := @FortyTwoI.WobbleBridge.zero_paradox
  have _ := @FortyTwoI.WobbleBridge.in42i_42
  have _ := @FortyTwoI.WobbleBridge.not_in42i_zero
  have _ := @FortyTwoI.WobbleBridge.in42i_42_and_ne
  have _ := @FortyTwoI.WobbleBridge.shift42C_conj
  have _ := @FortyTwoI.WobbleBridge.naiveSwitch_42
  have _ := @FortyTwoI.WobbleBridge.naiveSwitch_not_involutive
  have _ := @FortyTwoI.WobbleBridge.shift42_not_involutive
  have _ := @FortyTwoI.WobbleBridge.conjugated_tumble_involutive
  have _ := @FortyTwoI.WobbleBridge.orderDual_le_iff
  have _ := @FortyTwoI.WobbleBridge.zero_gt_one_orderDual
  have _ := @FortyTwoI.WobbleBridge.oneSided_bridge_insufficient
  have _ := @FortyTwoI.WobbleBridge.not_oneSided_iff_left_charged
  have _ := @FortyTwoI.WobbleBridge.not_twoSided_iff_charged
  have _ := @FortyTwoI.WobbleBridge.symmetry_forces_both_charges
  have _ := @FortyTwoI.WobbleBridge.oneSided_fails_of_twoSided_fails
  have _ := @FortyTwoI.WobbleBridge.analytic_charges_pair
  have _ := @FortyTwoI.WobbleBridge.exists_unique_int_fract
  have _ := @FortyTwoI.WobbleBridge.perronCoeff
  have _ := @FortyTwoI.WobbleBridge.perronZ
  have _ := @FortyTwoI.WobbleBridge.perronPhiRaw
  have _ := @FortyTwoI.WobbleBridge.perronZ_sum_terms
  have _ := @FortyTwoI.WobbleBridge.perron_residue_identity
  have _ := @FortyTwoI.WobbleBridge.riemannXi_eq_Complex_riemannXi
  have _ := @FortyTwoI.WobbleBridge.riemannXi_reflection
  have _ := @FortyTwoI.WobbleBridge.riemannXi_ne_zero_of_one_le_re
  have _ := @FortyTwoI.WobbleBridge.divisorZeroIndex₀_riemannXi_val_eq_zero
  have _ := @FortyTwoI.WobbleBridge.divisorZeroIndex₀_riemannXi_val_nontrivialZero
  have _ := @FortyTwoI.WobbleBridge.divisorZeroIndex₀_riemannXi_val_ne_one
  have _ := @FortyTwoI.WobbleBridge.eventually_norm_le_of_continuousAt
  have _ := @FortyTwoI.WobbleBridge.eventually_bound_of_eventuallyEq_analyticAt
  have _ := @FortyTwoI.WobbleBridge.analyticAt_perronPhiRaw_of_ne
  have _ := @FortyTwoI.WobbleBridge.perronPhiRaw_eventuallyEq_analyticAt_zero
  have _ := @FortyTwoI.WobbleBridge.perronPhiRaw_eventuallyEq_analyticAt_one
  have _ := @FortyTwoI.WobbleBridge.perronPhiRaw_eventuallyEq_analyticAt_zero_point
  have _ := @FortyTwoI.WobbleBridge.exists_holomorphicOn_of_finite_analytic_extensions
  have _ := @FortyTwoI.WobbleBridge.rectanglePerronZ
  have _ := @FortyTwoI.WobbleBridge.mem_rectanglePerronZ
  have _ := @FortyTwoI.WobbleBridge.perronExceptionSet
  have _ := @FortyTwoI.WobbleBridge.eventuallyEq_analyticAt_perronPhiRaw_on_exceptionSet
  have _ := @FortyTwoI.WobbleBridge.exists_perronPhi_holomorphic
  have _ := @FortyTwoI.WobbleBridge.perronBandZ
  have _ := @FortyTwoI.WobbleBridge.mem_perronBandZ_of_mem_rectangleBorder
  have _ := @FortyTwoI.WobbleBridge.exists_height_avoiding_perron_border
  have _ := @FortyTwoI.WobbleBridge.perron_rectangle_residue
  have _ := @FortyTwoI.WobbleBridge.exists_good_height_of_card
  have _ := @FortyTwoI.WobbleBridge.exists_perron_good_height
  have _ := @FortyTwoI.WobbleBridge.perronGoodHeight
  have _ := @FortyTwoI.WobbleBridge.perronGoodHeight_spec
  have _ := @FortyTwoI.WobbleBridge.perronGoodHeight_segment_bound
  have _ := @FortyTwoI.WobbleBridge.perronZeroSum
  have _ := @FortyTwoI.WobbleBridge.perron_rectangle_residue_at
  have _ := @FortyTwoI.WobbleBridge.perron_rectangle_residue_sum_eq
  have _ := @FortyTwoI.WobbleBridge.perronZeroSum_eq_residue
  have _ := @FortyTwoI.WobbleBridge.perron_rectangle_deform
  have _ := @FortyTwoI.WobbleBridge.norm_intervalIntegral_logDeriv_mul_cpow_div_le_lower
  have _ := @FortyTwoI.WobbleBridge.perron_horizontal_bounds
  have _ := @FortyTwoI.WobbleBridge.halfInteger_eq_floor_add_half
  have _ := @FortyTwoI.WobbleBridge.harmonic_cast_eq_sum_Icc
  have _ := @FortyTwoI.WobbleBridge.sum_inv_dist_half_integer_le
  have _ := @FortyTwoI.WobbleBridge.half_abs_sub_one_le_abs_log
  have _ := @FortyTwoI.WobbleBridge.perron_near_error_sum_le
  have _ := @FortyTwoI.WobbleBridge.perron_error_sum_bound
  have _ := @FortyTwoI.WobbleBridge.exists_local_zero_count_neg
  have _ := @FortyTwoI.WobbleBridge.chebyshev_psi_eq_sum_Ico_ceil_of_halfInteger
  have _ := @FortyTwoI.WobbleBridge.perron_rectangle_relation
  have _ := @FortyTwoI.WobbleBridge.perronZeroSum_bound
  have _ := @FortyTwoI.WobbleBridge.perron_left_edge_bound
  have _ := @FortyTwoI.WobbleBridge.chebyshevPrimeResonanceModel
  have _ := @FortyTwoI.WobbleBridge.chebyshevPrimeResonanceModel_explicitFormulaWithError
  have _ := @FortyTwoI.WobbleBridge.chebyshev_psi_monotone
  have _ := @FortyTwoI.WobbleBridge.chebyshev_psi_nonneg
  have _ := @FortyTwoI.WobbleBridge.primeSideVonKochBound_chebyshev_of_wobble
  have _ := @FortyTwoI.WobbleBridge.summable_riemannXi_divisorZeroIndex₀_inv_norm_mul_one_sub
  have _ := @FortyTwoI.WobbleBridge.summable_liTerm_add_one_sub_one
  have _ := @FortyTwoI.WobbleBridge.liCoeffPair
  have _ := @FortyTwoI.WobbleBridge.norm_liTerm_add_one_sub_le
  have _ := @FortyTwoI.WobbleBridge.summable_liTerm_add_one_sub
  trivial

end FortyTwoI.CheckWobbleBridge

#print axioms FortyTwoI.CheckWobbleBridge.bridge_receipt
#check FortyTwoI.ConjugateWaveClosure.Occupies
#check FortyTwoI.ConjugateWaveClosure.twoPrime
#check FortyTwoI.WobbleBridge.primeResonanceModelEquiv
#check FortyTwoI.WobbleBridge.HBridgeRequirements
#check FortyTwoI.WobbleBridge.crt110
#check FortyTwoI.ConjugateWaveClosure.tumble
#check FortyTwoI.ConjugateWaveClosure.kleinTumble
#check FortyTwoI.ConjugateWaveClosure.kleinOrbit

/-! ## Concrete tests of the analytic-core theorems -/

namespace FortyTwoI.WobbleBridge

open Complex
open FortyTwoI.ConjugateWaveClosure

-- 1. the strip bound applies at the first zero height
example : ‖completedRiemannZeta₀ ((1/2 : ℂ) + 14.134725 * Complex.I)‖ ≤ 2 / Real.pi + 5 / 6 :=
  norm_completedRiemannZeta₀_le_on_strip (by simp; norm_num) (by simp; norm_num)

-- 2. the ζ bound on the right half-plane
example : ‖riemannZeta (3 + 5 * Complex.I)‖ ≤ 2 :=
  norm_riemannZeta_le_two (by simp; norm_num)

-- 3. the strip function at the critical line is bounded
example : ‖stripG (2 + 3 * Complex.I)‖ ≤ 3 / 8 :=
  norm_stripG_le_on_re_two (by simp)

-- 4. the tumble rotation identities at a concrete point
example : quarterTumble (quarterTumble (1/4)) = tumble (1/4) := quarterTumble_sq _
example : quarterTumble (quarterTumble (quarterTumble (quarterTumble (3/4)))) = 3/4 :=
  quarterTumble_pow_four _
example : quarterTurn * (1 - quarterTurn⁻¹ * (2 + 3 * Complex.I)) =
    Complex.I - (2 + 3 * Complex.I) := quarterTurn_conj_tumble _

-- 5. the trivial-zero pair is a negative real at order 2
example : (auxPairLiTerm 2 0).re < 0 := auxPairLiTerm_re_neg (by norm_num)
example : (auxPairLiTerm 2 0).im = 0 := auxPairLiTerm_im 2 0

-- 6. the L3 witness
example : ((2 - (-2 : ℂ) ^ 3 - (-2 : ℂ)⁻¹ ^ 3).re) > 0 := liPair_re_odd_neg_two 1

-- 7. Gamma growth at 5 (Gamma 5 = 24)
example : (24:ℝ) ≤ (5:ℝ) ^ (5:ℝ) := by
  have h := Gamma_le_self_pow (x := 5) (by norm_num)
  have hg : Real.Gamma 5 = 24 := by
    have := Real.Gamma_nat_eq_factorial 4
    rw [show ((4:ℕ)+1 : ℝ) = 5 by norm_num,
      show (((Nat.factorial 4 : ℕ)) : ℝ) = 24 by norm_num] at this
    exact this
  rwa [hg] at h

-- 8. the removable value at the pole is the residue
example : zetaSubMul 1 = 1 := by
  have hΓ : Complex.Gamma (3/2) = ((Real.pi ^ (1/2:ℝ) * (1/2) : ℝ) : ℂ) := by
    have h2 := Complex.Gamma_add_one ((1:ℂ)/2) (by norm_num)
    rw [show (1:ℂ)/2 + 1 = 3/2 by ring] at h2
    rw [h2, Complex.Gamma_one_half_eq]
    rw [show ((Real.pi : ℂ) ^ ((1:ℂ)/2)) = ((Real.pi ^ (1/2:ℝ) : ℝ) : ℂ) by
      rw [show ((1:ℂ)/2) = ((1/2:ℝ) : ℂ) by push_cast; ring]
      exact (Complex.ofReal_cpow Real.pi_pos.le _).symm]
    push_cast
    ring
  have hpi : (Real.pi : ℂ) ^ (-(1:ℂ)/2) = ((Real.pi ^ (-(1/2:ℝ)) : ℝ) : ℂ) := by
    rw [show (-(1:ℂ)/2) = ((-(1/2:ℝ)) : ℂ) by push_cast; ring]
    exact (Complex.ofReal_cpow Real.pi_pos.le _).symm
  have hden : 2 * (Real.pi : ℂ) ^ (-(1:ℂ)/2) * Complex.Gamma (3/2) = 1 := by
    rw [hΓ, hpi]
    rw [show (2:ℂ) = ((2:ℝ) : ℂ) by norm_num]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    rw [show (2:ℝ) * Real.pi ^ (-(1/2:ℝ)) * (Real.pi ^ (1/2:ℝ) * (1/2)) = 1 by
      have h : Real.pi ^ (-(1/2:ℝ)) * Real.pi ^ (1/2:ℝ) = 1 := by
        rw [← Real.rpow_add Real.pi_pos]
        norm_num
      linarith]
    norm_num
  unfold zetaSubMul
  rw [show (1:ℂ)/2 + 1 = 3/2 by ring, hden]
  norm_num

end FortyTwoI.WobbleBridge
