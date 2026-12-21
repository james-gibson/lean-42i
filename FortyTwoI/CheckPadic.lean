import FortyTwoI.Padic

/-- One receipt for the p-adic layer: every checked theorem is used here, so a
    single axiom inspection covers the file. -/
theorem padic_receipt : True := by
  have _ := @FortyTwoI.Padic.mem_primeFactors_iff_factorization_ne_zero
  have _ := @FortyTwoI.Padic.padicNorm_le_one_iff
  have _ := @FortyTwoI.Padic.padicNorm_eq_one_iff
  have _ := FortyTwoI.Padic.padicNorm_sum_le (ι := ℕ) (p := 2)
  trivial

#print axioms padic_receipt
