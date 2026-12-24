import FortyTwoI.Analytic.LiConverse
import FortyTwoI.Analytic.LiModulusSubset
import FortyTwoI.Analytic.LiConverseAssembly
import FortyTwoI.Analytic.LiTail
import FortyTwoI.Analytic.EulerTwo

namespace FortyTwoI.CheckLiConverse

/-- One receipt for the Li-converse single-pair layer. -/
theorem li_converse_receipt : True := by
  have _ := @FortyTwoI.Analytic.LiConverse.liPair_re_eq
  have _ := @FortyTwoI.Analytic.LiConverse.liPair_re_nonneg_of_norm_eq_one
  have _ := @FortyTwoI.Analytic.LiConverse.liPair_inv
  have _ := @FortyTwoI.Analytic.LiConverse.cos_nat_mul_frequently_ge_half
  have _ := @FortyTwoI.Analytic.LiConverse.re_pow_eq_norm_pow_mul_cos
  have _ := @FortyTwoI.Analytic.LiConverse.liPair_re_frequently_neg_of_one_lt_norm
  have _ := @FortyTwoI.Analytic.LiConverse.two_lt_add_inv_of_pos_of_ne_one
  have _ := @FortyTwoI.Analytic.LiConverse.two_pow_64_is_rat_sq
  have _ := @FortyTwoI.Analytic.LiConverse.two_pow_odd_class
  have _ := @FortyTwoI.Analytic.LiConverse.prime_not_rat_sq
  have _ := @FortyTwoI.Analytic.LiConverse.liPair_re_neg_of_one_lt_real
  have _ := @FortyTwoI.Analytic.LiConverse.liPair_re_neg_at_two_pow_63_65
  have _ := @FortyTwoI.Analytic.LiConverse.liPair_re_neg_of_arg_mod_pi_zero
  have _ := @FortyTwoI.Analytic.LiConverse.liPair_re_neg_at_two_pow_63_65_of_arg_mod_pi_zero
  have _ := @FortyTwoI.Analytic.LiConverse.pi_rpow_exp_bounds
  have _ := @FortyTwoI.Analytic.LiConverse.pi_rpow_exp_not_nat
  have _ := @FortyTwoI.Analytic.LiConverse.at_most_one_prime_pi_pow_e_square_class
  have _ := @FortyTwoI.Analytic.LiConverse.at_most_one_prime_pi_pow_e_phase_shift
  have _ := @FortyTwoI.Analytic.LiConverse.no_prime_pi_pow_e_phase_shift_zero
  have _ := @FortyTwoI.Analytic.LiConverse.at_most_one_prime_square_class
  have _ := @FortyTwoI.Analytic.LiConverse.at_most_one_prime_phase_shift
  have _ := @FortyTwoI.Analytic.LiConverse.zero_primes_square_class_of_irrational
  have _ := @FortyTwoI.Analytic.LiConverse.exp_pi_bounds
  have _ := @FortyTwoI.Analytic.LiConverse.exp_pi_not_nat
  have _ := @FortyTwoI.Analytic.LiConverse.at_most_one_prime_exp_pi_square_class
  have _ := @FortyTwoI.Analytic.LiConverse.at_most_one_prime_exp_pi_phase_shift
  have _ := @FortyTwoI.Analytic.LiConverse.no_prime_exp_pi_phase_shift_zero
  have _ := @FortyTwoI.Analytic.LiConverse.square_class_collapse
  have _ := @FortyTwoI.Analytic.LiConverse.phase_class_collapse
  have _ := @FortyTwoI.Analytic.LiConverse.square_class_primes_subsingleton
  have _ := @FortyTwoI.Analytic.LiConverse.phase_class_primes_subsingleton
  have _ := @FortyTwoI.Analytic.LiConverse.exp_pi_square_class_primes_empty_of_irrational
  have _ := @FortyTwoI.Analytic.LiConverse.liPair_re_le_of_one_le_norm
  have _ := @FortyTwoI.Analytic.LiConverse.liPair_re_le_of_dominant
  have _ := @FortyTwoI.Analytic.LiConverse.liPair_sum_re_frequently_neg_fin_one_two
  have _ := @FortyTwoI.Analytic.LiConverse.angleErr_frequently_lt (Fin 1) _ (fun _ => (0 : ℝ))
  have _ := @FortyTwoI.Analytic.LiConverse.cos_nat_mul_frequently_ge_half_fin (Fin 1) _ (fun _ => (0 : ℝ))
  have _ := @FortyTwoI.Analytic.LiConverse.liPair_sum_re_frequently_neg_fin_two_two
  have _ := @FortyTwoI.Analytic.LiModulusSubset.zval_norm_le_one_add_inv
  have _ := @FortyTwoI.Analytic.LiModulusSubset.exists_finite_dominant_modulus_subset
  have _ := @FortyTwoI.Analytic.LiModulusSubset.exists_finite_dominant_modulus_subset_of_offline
  have _ := @FortyTwoI.Analytic.LiConverseAssembly.pairOf_eq_liPair
  have _ := @FortyTwoI.Analytic.LiConverseAssembly.pairOf_sum_frequently_le_of_dominant
  have _ := @FortyTwoI.Analytic.LiConverseAssembly.li_converse_of_tail_small
  have _ := @FortyTwoI.Analytic.LiConverseAssembly.li_converse_xi
  have _ := @FortyTwoI.Analytic.LiConverseAssembly.li_converse_of_offline_and_tail
  have _ := @FortyTwoI.Analytic.LiTail.nontrivialZero_of_zeroIndex
  have _ := @FortyTwoI.Analytic.LiTail.w_norm_le
  have _ := @FortyTwoI.Analytic.LiTail.pairOf_norm_le
  have _ := @FortyTwoI.Analytic.LiTail.tail_eventually_le
  have _ := @FortyTwoI.Analytic.LiTail.exists_finite_dominant_wval_subset
  have _ := @FortyTwoI.Analytic.LiTail.li_converse_full
  have _ := @FortyTwoI.Analytic.LiTail.liCoeffPair_re_nonneg_of_all_wobble_zero
  have _ := @FortyTwoI.Analytic.LiTail.li_criterion_iff_wobble_zero
  have _ := @FortyTwoI.Analytic.LiTail.exists_zeroIndex_eq_of_nontrivialZero
  have _ := @FortyTwoI.Analytic.LiTail.li_criterion_iff_RhStatement
  have _ := @FortyTwoI.Analytic.EulerTwo.two_pow_euler_id_eq_half
  have _ := @FortyTwoI.Analytic.EulerTwo.wobble_two_pow_euler_id_zero
  have _ := @FortyTwoI.Analytic.EulerTwo.departure_two_pow_euler_id_zero
  have _ := @FortyTwoI.Analytic.EulerTwo.kleinTumble_two_pow_euler_id
  have _ := @FortyTwoI.Analytic.EulerTwo.half_euler_rotation
  have _ := @FortyTwoI.Analytic.EulerTwo.cos_half_euler_zero
  have _ := @FortyTwoI.Analytic.EulerTwo.liPair_re_eq_two_of_cos_zero
  have _ := @FortyTwoI.Analytic.EulerTwo.zeta6_cos
  have _ := @FortyTwoI.Analytic.EulerTwo.zeta6_half
  have _ := @FortyTwoI.Analytic.EulerTwo.no_fold_gt_two_preserves_strip
  have _ := @FortyTwoI.Analytic.EulerTwo.strip_symm_of_re_formula
  have _ := @FortyTwoI.Analytic.EulerTwo.seam_7_13_not_strip_symm
  have _ := @FortyTwoI.Analytic.EulerTwo.opposing_tans_cancel
  have _ := @FortyTwoI.Analytic.EulerTwo.tan_pi_div_e_ne_one
  have _ := @FortyTwoI.Analytic.LiConverse.liPair_re_frequently_neg
  trivial

end FortyTwoI.CheckLiConverse

#print axioms FortyTwoI.CheckLiConverse.li_converse_receipt
