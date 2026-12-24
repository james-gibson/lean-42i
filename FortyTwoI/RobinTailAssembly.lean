import FortyTwoI.WobbleWavePipeline
import FortyTwoI.RingBoundary

/-!
# Final assembly of the missing Robin/Schoenfeld tail step

Ring 4's `robin_search_space_reduction` needs an asymptotic tail
`∀ n > N₀, σ(n) < e^γ n log log n` supplied by the classical von Koch/Schoenfeld
route. That step is deep analytic number theory (Schoenfeld 1976; Robin 1984) and is
**not** in mathlib, so it cannot be discharged unconditionally here.

What is formalized here is the **final assembly**: two named analytic inputs, each
stated as an exact Lean proposition, imply the Robin tail above `N₀`:

1. `ExplicitMertensBound`: Robin's explicit Mertens-product inequality
   `∏_{p ≤ x} (1 − 1/p)⁻¹ < e^γ log x` for `x ≥ X₁` (classically from Schoenfeld's
   `|ψ(x) − x| ≤ (1/8π)√x log²x` under RH).
2. `RobinStructuralBound`: Robin's structural reduction of any `n > N₀` to that
   Mertens product at `x = log n` (via colossally abundant extremals).

The arithmetic assembly from these two inputs is proved unconditionally, with zero
`sorry` and standard axioms only. The two analytic inputs stay named and unproved;
`RobinSplitCriterion` is therefore still **not** crossed off.
-/

namespace FortyTwoI.RobinTailAssembly

open FortyTwoI.WobbleWavePipeline

/-- The Mertens product over primes `p ≤ x`, as a finite product over ℕ. -/
noncomputable def mertensProduct (x : ℝ) : ℝ :=
  ∏ p ∈ (Finset.range (Nat.floor x + 1)).filter Nat.Prime,
    ((1 : ℝ) - (p : ℝ)⁻¹)⁻¹

/-- Schoenfeld's explicit von Koch bound (1976, conditional on RH), named here as a
Prop. Its derivation requires an explicit zero-free region plus a numerical zero
verification and is not asserted. -/
def SchoenfeldVonKoch : Prop :=
  ∀ x : ℝ, 599 ≤ x →
    |Chebyshev.psi x - x| ≤ (1 / (8 * Real.pi)) * Real.sqrt x * (Real.log x) ^ 2

/-- Analytic input 1: Robin's explicit Mertens-product inequality above `X₁`. -/
def ExplicitMertensBound (eulerGamma X₁ : ℝ) : Prop :=
  ∀ x : ℝ, X₁ ≤ x → mertensProduct x < Real.exp eulerGamma * Real.log x

/-- Analytic input 2: Robin's structural bound reducing `σ(n)/n` to the Mertens
product at `x = log n` for every `n > N₀`. -/
def RobinStructuralBound (N₀ : ℕ) : Prop :=
  ∀ n : ℕ, N₀ < n → (sigma n : ℝ) / n ≤ mertensProduct (Real.log n)

/-- **Final assembly**: the two analytic inputs plus the elementary side
condition `X₁ ≤ log n` give the Robin tail `σ(n) < e^γ n log log n` for all
`n > N₀`. No new axiom; the analytic inputs are named hypotheses, not theorems. -/
theorem robin_tail_assembly (eulerGamma X₁ : ℝ) (N₀ : ℕ)
    (hX₁ : ∀ n : ℕ, N₀ < n → X₁ ≤ Real.log n)
    (hmertens : ExplicitMertensBound eulerGamma X₁)
    (hstruct : RobinStructuralBound N₀) :
    ∀ n : ℕ, N₀ < n → (sigma n : ℝ) < robinCeiling eulerGamma n := by
  intro n hn
  have hnpos_nat : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos_nat
  have hdiv : (sigma n : ℝ) / n ≤ mertensProduct (Real.log n) := hstruct n hn
  have hprod : mertensProduct (Real.log n) <
      Real.exp eulerGamma * Real.log (Real.log n) :=
    hmertens (Real.log n) (hX₁ n hn)
  have hσdiv : (sigma n : ℝ) / (n : ℝ) <
      Real.exp eulerGamma * Real.log (Real.log n) := lt_of_le_of_lt hdiv hprod
  have hmul := (div_lt_iff₀ hnpos).mp hσdiv
  simpa [robinCeiling, mul_assoc, mul_comm, mul_left_comm] using hmul

/-- Composed with Ring 4's finite/infinite split: the two analytic inputs plus a
finite check on `5040 < n ≤ N₀` give `RobinSplitCriterion`. -/
theorem robin_criterion_conditional (eulerGamma X₁ : ℝ) (N₀ : ℕ)
    (hX₁ : ∀ n : ℕ, N₀ < n → X₁ ≤ Real.log n)
    (hmertens : ExplicitMertensBound eulerGamma X₁)
    (hstruct : RobinStructuralBound N₀)
    (hfin : ∀ n : ℕ, Nat.factorial 7 < n → n ≤ N₀ →
      (sigma n : ℝ) < robinCeiling eulerGamma n) :
    RobinSplitCriterion eulerGamma :=
  FortyTwoI.RingBoundary.robin_search_space_reduction eulerGamma N₀
    (robin_tail_assembly eulerGamma X₁ N₀ hX₁ hmertens hstruct) hfin

/-- **`Schoenfeld ⇒ Robin`, with the two deep analytic steps named explicitly.**
`hSM` (Schoenfeld's ψ bound ⇒ explicit Mertens product) and `hstruct` (Robin's
colossally-abundant reduction) are classical results not proved here; the final
arithmetic assembly and the finite/infinite split are unconditional. -/
theorem robin_criterion_of_schoenfeld (eulerGamma X₁ : ℝ) (N₀ : ℕ)
    (hSchoenfeld : SchoenfeldVonKoch)
    (hSM : SchoenfeldVonKoch → ExplicitMertensBound eulerGamma X₁)
    (hstruct : RobinStructuralBound N₀)
    (hX₁ : ∀ n : ℕ, N₀ < n → X₁ ≤ Real.log n)
    (hfin : ∀ n : ℕ, Nat.factorial 7 < n → n ≤ N₀ →
      (sigma n : ℝ) < robinCeiling eulerGamma n) :
    RobinSplitCriterion eulerGamma :=
  robin_criterion_conditional eulerGamma X₁ N₀ hX₁ (hSM hSchoenfeld) hstruct hfin

end FortyTwoI.RobinTailAssembly
