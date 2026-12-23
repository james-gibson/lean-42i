import FortyTwoI.Padic

namespace FortyTwoI.CheckPadic

/-- One receipt for the p-adic layer: every checked theorem is used here, so a
    single axiom inspection covers the file. -/
theorem padic_receipt : True := by
  have _ := @FortyTwoI.Padic.mem_primeFactors_iff_factorization_ne_zero
  have _ := @FortyTwoI.Padic.padicNorm_le_one_iff
  have _ := @FortyTwoI.Padic.padicNorm_eq_one_iff
  have _ := FortyTwoI.Padic.padicNorm_sum_le (ι := ℕ) (p := 2)
  have _ := FortyTwoI.Padic.padicNorm_sum_lt (ι := ℕ) (p := 2)
  have _ := FortyTwoI.Padic.padicNorm_sum_eq_of_lt (ι := ℕ) (p := 2)
  have _ := @padicNorm.add_eq_max_of_ne
  trivial

end FortyTwoI.CheckPadic

#print axioms FortyTwoI.CheckPadic.padic_receipt
