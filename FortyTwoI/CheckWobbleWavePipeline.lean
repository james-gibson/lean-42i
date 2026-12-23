import FortyTwoI.WobbleWavePipeline

namespace FortyTwoI.CheckWobbleWavePipeline

/-- One receipt for the wave-pipeline layer: every checked theorem is used
    here, so a single axiom inspection covers the file. -/
theorem wave_pipeline_receipt : True := by
  have _ := @FortyTwoI.WobbleWavePipeline.marginCapacity_defaultMarginVector
  have _ := @FortyTwoI.WobbleWavePipeline.normalizedWobble_lt_one
  have _ := @FortyTwoI.WobbleWavePipeline.normalizedWobble_lt_one_of_capacity
  have _ := @FortyTwoI.WobbleWavePipeline.marginCapacity_alt
  have _ := @FortyTwoI.WobbleWavePipeline.half_lt_marginCapacity_alt
  have _ := @FortyTwoI.WobbleWavePipeline.normalizedWobble_alt_lt_one
  have _ := @FortyTwoI.WobbleWavePipeline.normalizedWobble_unbounded
  have _ := @FortyTwoI.WobbleWavePipeline.normalizedWobble_eq_zero_iff
  have _ := @FortyTwoI.WobbleWavePipeline.marginCapacity_alt_ne_zero
  have _ := @FortyTwoI.WobbleWavePipeline.marginCapacity_alt_pos
  have _ := @FortyTwoI.WobbleWavePipeline.normalizedWobble_alt_eq_zero_iff
  have _ := @FortyTwoI.WobbleWavePipeline.projected_wave_decomposition
  have _ := @FortyTwoI.WobbleWavePipeline.wobbleWave_eq_one_iff
  have _ := @FortyTwoI.WobbleWavePipeline.mirrorWobbleEnvelope_eq_one_iff
  have _ := @FortyTwoI.WobbleWavePipeline.riemann_invariance_of_normalizedWobble_zero
  have _ := @FortyTwoI.WobbleWavePipeline.riemann_invariance_42i_of_H_bridge
  have _ := @FortyTwoI.WobbleWavePipeline.normalizedWobble_eq_zero_of_H_bridge
  have _ := @FortyTwoI.WobbleWavePipeline.wobbleWave_eq_one_of_H_bridge
  have _ := @FortyTwoI.WobbleWavePipeline.mirrorWobbleEnvelope_eq_one_of_H_bridge
  have _ := @FortyTwoI.WobbleWavePipeline.sigma_mul_prime
  have _ := @FortyTwoI.WobbleWavePipeline.abundance_mul_prime
  have _ := @FortyTwoI.WobbleWavePipeline.survivor_mul_prime
  have _ := @FortyTwoI.WobbleWavePipeline.abundance_primorial_two_three_five_seven_eleven
  have _ := @FortyTwoI.WobbleWavePipeline.abundance_mul_survivor
  have _ := @FortyTwoI.WobbleWavePipeline.invZeta2Product_append_prime_lt
  have _ := @FortyTwoI.WobbleWavePipeline.inv_riemannZeta_two
  have _ := @FortyTwoI.WobbleWavePipeline.milestone_prefix_pairs_cancel
  have _ := @FortyTwoI.WobbleWavePipeline.primorial_first100PrimesRev
  have _ := @FortyTwoI.WobbleWavePipeline.trivialZeroMargin_pos
  have _ := @FortyTwoI.WobbleWavePipeline.robinSplitCriterion_scope
  have _ := @FortyTwoI.WobbleWavePipeline.sigma_twelve
  have _ := @FortyTwoI.WobbleWavePipeline.sigma_5040
  have _ := @FortyTwoI.WobbleWavePipeline.exp_eulerMascheroni_lt
  have _ := @FortyTwoI.WobbleWavePipeline.log_log_5040_lt
  have _ := @FortyTwoI.WobbleWavePipeline.robin_seven_factorial_exception
  have _ := @FortyTwoI.WobbleWavePipeline.robin_unguarded_fails_at_twelve
  have _ := @FortyTwoI.WobbleWavePipeline.robin_ceiling_fails_at_twelve
  have _ := @FortyTwoI.WobbleWavePipeline.eventually_dominates
  have _ := @FortyTwoI.WobbleWavePipeline.resonance_contradicts_vonKoch
  have _ := @FortyTwoI.WobbleWavePipeline.wobble_eq_zero_of_bounds
  have _ := @FortyTwoI.WobbleWavePipeline.riemann_invariance_42i_of_bounds
  have _ := @FortyTwoI.WobbleWavePipeline.primeSideVonKochBound_of_explicitFormula
  have _ := @FortyTwoI.WobbleWavePipeline.primeSideVonKochBound_of_explicitFormulaWithError
  have _ := @FortyTwoI.WobbleWavePipeline.sqrt_log_sq_add_two_le
  have _ := @FortyTwoI.WobbleWavePipeline.half_le_sqrt_mul_log_sq
  have _ := @FortyTwoI.WobbleWavePipeline.primeSideVonKochBound_of_onHalfIntegers
  trivial

end FortyTwoI.CheckWobbleWavePipeline

#print axioms FortyTwoI.CheckWobbleWavePipeline.wave_pipeline_receipt
#check FortyTwoI.WobbleWavePipeline.defaultMarginVector
#check FortyTwoI.WobbleWavePipeline.wobbleMargin
#check FortyTwoI.WobbleWavePipeline.normalizedWobble
#check FortyTwoI.WobbleWavePipeline.referenceWave
#check FortyTwoI.WobbleWavePipeline.wobbleWave
#check FortyTwoI.WobbleWavePipeline.mirrorWobbleEnvelope
#check FortyTwoI.WobbleWavePipeline.riemann_invariance_42i
#check FortyTwoI.WobbleWavePipeline.sigma
#check FortyTwoI.WobbleWavePipeline.abundance
#check FortyTwoI.WobbleWavePipeline.survivor
#check FortyTwoI.WobbleWavePipeline.primorial
#check FortyTwoI.WobbleWavePipeline.invZeta2Product
#check FortyTwoI.WobbleWavePipeline.first100Primes
#check FortyTwoI.WobbleWavePipeline.PrimeResonanceModel
#check FortyTwoI.WobbleWavePipeline.OffLineResonanceSpike
#check FortyTwoI.WobbleWavePipeline.PrimeSideVonKochBound
