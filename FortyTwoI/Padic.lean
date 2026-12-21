import Mathlib

/-!
# The p-adic address

The non-archimedean companion of the archimedean plane. On `ℚ` the `p`-adic
absolute value reads the *address* `v_p` of a rational: `‖q‖_p = p^(-v_p q)`,
so the valuation is the height and the norm is `p` to the minus height.

What this file locks:

- the support of the address is the support of the radical
  (`mem_primeFactors_iff_factorization_ne_zero`): a prime divides `n` exactly
  when the `p`-adic valuation of `n` does not vanish;
- the unit ball is the valuation ring, and the unit circle is the null set of
  the address (`padicNorm_le_one_iff`, `padicNorm_eq_one_iff`);
- the strong triangle inequality iterated over a finite sum
  (`padicNorm_sum_le_max'`): no cancellation can make a sum larger than its
  largest term - the property the archimedean absolute value does not have.

The archimedean counterpart in this repository is the wobble `|re s - 1/2|` of
`FortyTwoI.Analytic`; here the analogous height is the valuation.
-/

namespace FortyTwoI.Padic

open Finset

/-- The support of the radical is the support of the `p`-adic address: a prime
    divides `n` exactly when the `p`-adic valuation of `n` is nonzero. -/
theorem mem_primeFactors_iff_factorization_ne_zero {n p : ℕ} (hn : n ≠ 0) :
    p ∈ n.primeFactors ↔ p.Prime ∧ n.factorization p ≠ 0 := by
  rw [Nat.mem_primeFactors]
  exact ⟨fun ⟨hp, hd, _⟩ => ⟨hp, (hp.factorization_pos_of_dvd hn hd).ne'⟩,
    fun ⟨hp, h⟩ => ⟨hp, Nat.dvd_of_factorization_pos h, hn⟩⟩

/-- The `p`-adic unit ball is the valuation ring: `‖q‖ ≤ 1` iff `v_p q ≥ 0`. -/
theorem padicNorm_le_one_iff {p : ℕ} [hp : Fact p.Prime] {q : ℚ} (hq : q ≠ 0) :
    padicNorm p q ≤ 1 ↔ 0 ≤ padicValRat p q := by
  rw [padicNorm.eq_zpow_of_ne_zero hq, zpow_le_one_iff_right₀ (by exact_mod_cast hp.out.one_lt)]
  omega

/-- The `p`-adic unit circle is the null set of the address: `‖q‖ = 1` iff
    `v_p q = 0`. -/
theorem padicNorm_eq_one_iff {p : ℕ} [hp : Fact p.Prime] {q : ℚ} (hq : q ≠ 0) :
    padicNorm p q = 1 ↔ padicValRat p q = 0 := by
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.out.one_lt
  rw [padicNorm.eq_zpow_of_ne_zero hq, zpow_eq_one_iff_right₀ (by linarith : (0:ℚ) ≤ p) hp1.ne']
  omega

/-- The strong triangle inequality iterated: if every term of a finite sum is
    bounded by `M`, so is the sum. No cancellation can raise a sum above its
    biggest term - the ultrametric property, which the archimedean absolute
    value does not have. -/
theorem padicNorm_sum_le {ι : Type*} {p : ℕ} [hp : Fact p.Prime] (s : Finset ι)
    (f : ι → ℚ) {M : ℚ} (hM : ∀ i ∈ s, padicNorm p (f i) ≤ M) (hM0 : 0 ≤ M) :
    padicNorm p (∑ i ∈ s, f i) ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => rwa [Finset.sum_empty, padicNorm.zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (padicNorm.nonarchimedean.trans (max_le ?_ ?_))
    · exact hM a (Finset.mem_insert_self a s)
    · exact ih (fun i hi => hM i (Finset.mem_insert_of_mem hi))

/-- If every term of a finite sum has norm strictly below `C`, so does the sum. -/
theorem padicNorm_sum_lt {ι : Type*} {p : ℕ} [hp : Fact p.Prime] (s : Finset ι)
    (f : ι → ℚ) {C : ℚ} (hC : 0 < C) (h : ∀ i ∈ s, padicNorm p (f i) < C) :
    padicNorm p (∑ i ∈ s, f i) < C := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, padicNorm.zero]
    exact hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine lt_of_le_of_lt padicNorm.nonarchimedean (max_lt ?_ ?_)
    · exact h a (Finset.mem_insert_self a s)
    · exact ih (fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- A strictly dominating term determines the norm of a finite sum: there is no
    p-adic cancellation. This is `padicNorm.add_eq_max_of_ne` iterated. -/
theorem padicNorm_sum_eq_of_lt {ι : Type*} {p : ℕ} [hp : Fact p.Prime] (s : Finset ι)
    (f : ι → ℚ) {j : ι} (hj : j ∈ s)
    (h : ∀ i ∈ s, i ≠ j → padicNorm p (f i) < padicNorm p (f j)) :
    padicNorm p (∑ i ∈ s, f i) = padicNorm p (f j) := by
  classical
  have hsplit : ∑ i ∈ s, f i = f j + ∑ i ∈ s.erase j, f i := by
    rw [Finset.add_sum_erase _ f hj]
  rw [hsplit]
  rcases Finset.eq_empty_or_nonempty (s.erase j) with he | hne
  · rw [he, Finset.sum_empty, add_zero]
  · obtain ⟨i, hi⟩ := hne
    rw [Finset.mem_erase] at hi
    have hpos : 0 < padicNorm p (f j) :=
      lt_of_le_of_lt (padicNorm.nonneg _) (h i hi.2 hi.1)
    have hlt : padicNorm p (∑ i ∈ s.erase j, f i) < padicNorm p (f j) :=
      padicNorm_sum_lt _ _ hpos (fun i hi => by
        rw [Finset.mem_erase] at hi
        exact h i hi.2 hi.1)
    rw [padicNorm.add_eq_max_of_ne hlt.ne.symm, max_eq_left hlt.le]

end FortyTwoI.Padic
