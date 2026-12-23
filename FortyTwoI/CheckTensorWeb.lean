import FortyTwoI.TensorWeb

namespace FortyTwoI.CheckTensorWeb

/-- One receipt for the tensor-web layer: every checked theorem is used here,
    so a single axiom inspection covers the file. -/
theorem tensor_web_receipt : True := by
  have _ := @FortyTwoI.TensorWeb.KleinWeb.r_invol
  have _ := @FortyTwoI.TensorWeb.chi_mul_self
  have _ := @FortyTwoI.TensorWeb.comp_apply
  have _ := @FortyTwoI.TensorWeb.comp_sum
  have _ := @FortyTwoI.TensorWeb.comp_of_invariant
  have _ := @FortyTwoI.TensorWeb.comp_comp
  have _ := @FortyTwoI.TensorWeb.comp_precomp_r
  have _ := @FortyTwoI.TensorWeb.comp_precomp_c
  have _ := @FortyTwoI.TensorWeb.comp_precomp_r_c
  have _ := @FortyTwoI.TensorWeb.comp_precomp_c_r
  have _ := @FortyTwoI.TensorWeb.comp_precomp_r_r
  have _ := @FortyTwoI.TensorWeb.mulWeb
  have _ := @FortyTwoI.TensorWeb.inv_eq_star_of_norm_one
  have _ := @FortyTwoI.TensorWeb.comp_mulWeb_log
  have _ := @FortyTwoI.TensorWeb.comp_mulWeb_cos
  have _ := @FortyTwoI.TensorWeb.comp_eq_zero_of_r_eq_c
  have _ := @FortyTwoI.TensorWeb.comp_planeWeb_eq_zero_at_half
  have _ := @FortyTwoI.TensorWeb.comp_mulWeb_eq_zero_on_circle
  have _ := @FortyTwoI.TensorWeb.planeWeb
  have _ := @FortyTwoI.TensorWeb.wobbleFun
  have _ := @FortyTwoI.TensorWeb.wobble_comp
  have _ := @FortyTwoI.TensorWeb.r_even_iff_comp_odd_eq_zero
  have _ := @FortyTwoI.TensorWeb.omega
  have _ := @FortyTwoI.TensorWeb.omega_pow_three
  have _ := @FortyTwoI.TensorWeb.omega_im_pos
  have _ := @FortyTwoI.TensorWeb.omega_ne_one
  have _ := @FortyTwoI.TensorWeb.one_add_omega_add_omega_sq
  have _ := @FortyTwoI.TensorWeb.CubicWeb
  have _ := @FortyTwoI.TensorWeb.comp3
  have _ := @FortyTwoI.TensorWeb.comp3_sum
  have _ := @FortyTwoI.TensorWeb.comp3_of_invariant
  have _ := @FortyTwoI.TensorWeb.reflOmega
  have _ := @FortyTwoI.TensorWeb.norm_omega
  have _ := @FortyTwoI.TensorWeb.omega_mul_star_omega
  have _ := @FortyTwoI.TensorWeb.reflOmega_invol
  have _ := @FortyTwoI.TensorWeb.omega_reflections_not_commute
  have _ := @FortyTwoI.TensorWeb.omega_reflections_product_three
  have _ := @FortyTwoI.TensorWeb.invol_mul_invol_of_commute
  have _ := @FortyTwoI.TensorWeb.omega_not_product_of_commuting
  have _ := @FortyTwoI.TensorWeb.exists_conj_threeCycle_inv
  have _ := @FortyTwoI.TensorWeb.not_conj_threeCycle_inv_in_even
  trivial

end FortyTwoI.CheckTensorWeb

#print axioms FortyTwoI.CheckTensorWeb.tensor_web_receipt
