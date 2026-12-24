Feature: FortyTwoI von Koch to Wobble_0 Reduction Chain
  As a 42i formal ledger auditor
  I want to trace the zero-sorry dependency chain from a pointwise von Koch bound
  through DyadicPsiOscillation and Wobble_Li to Wobble_0 s = 0
  So that every proved reduction step is isolated from the three open analytic inputs

  Background:
    Given a Li pair coefficient sequence "liCoeffPair : ℕ → ℂ"
    And a Chebyshev-type prime counting function "ψ : ℝ → ℝ"
    And a positive constant "K : ℝ" with "hK : 0 < K"
    And the Ring 2 pointwise hypothesis "hvk : ∀ x : ℝ, 2 ≤ x → |ψ x - x| ≤ K * √x * (log x)^2"
    And the Ring 2-to-Ring 3 bridge "hBridge : DyadicPsiOscillation ψ ((4 * √2 + 1) * K) → ∀ n : ℕ, 0 ≤ (liCoeffPair n).re"
    And the Ring 3 converse "hLiConverse : (∀ n : ℕ, 0 ≤ (liCoeffPair n).re) → ∀ s : ℂ, NontrivialZero s → max (Wobble_Li s) (Wobble_Li (1 - s)) ≤ 1"

  Scenario: Pointwise von Koch bound induces the dyadic (x, 2x] oscillation envelope
    When "dyadicPsiOscillation_of_vonKoch" is applied to "ψ", "K", "hK", and "hvk"
    Then it yields "hOsc : DyadicPsiOscillation ψ C" with "C = (4 * √2 + 1) * K"
    And the dyadic remainder satisfies "|(ψ (2 * x) - ψ x) - x| ≤ C * √x * (log x)^2" for all "x ≥ 2"

  Scenario: Dyadic oscillation instantiates ForcingProfile and extracts Li positivity
    Given "hOsc : DyadicPsiOscillation ψ C"
    When "vonKochForcingProfile" constructs "fp : ForcingProfile liCoeffPair"
    Then "fp.primeBound" is defined as "DyadicPsiOscillation ψ C"
    And "fp.forces_li_nonneg" is defined as "hBridge"
    When "liCoeffPair_nonneg_of_forcingProfile" is applied to "fp" and "hOsc"
    Then it extracts "hPos : ∀ n : ℕ, 0 ≤ (liCoeffPair n).re"

  Scenario: Li positivity implies the paired Wobble_Li unit bound
    Given "hPos : ∀ n : ℕ, 0 ≤ (liCoeffPair n).re"
    When "hLiBound_of_liCoeffPair_nonneg" applies "hLiConverse" to "hPos"
    Then it produces "hLiBound : ∀ s : ℂ, NontrivialZero s → max (Wobble_Li s) (Wobble_Li (1 - s)) ≤ 1"

  Scenario: Off-line nontrivial zero contradicts the paired Wobble_Li unit bound
    Given a nontrivial zero "s : ℂ" with "hz : NontrivialZero s" and "hstrip : 0 < s.re ∧ s.re < 1"
    And "hLiBound s hz : max (Wobble_Li s) (Wobble_Li (1 - s)) ≤ 1"
    When "wobble_0_eq_zero_of_le_one_max_wobble_Li" assumes for contradiction "hoff : Wobble_0 s ≠ 0"
    Then "wobble_0_eq_zero_iff s" converts "hoff" into "hre : s.re ≠ 1 / 2"
    And "one_lt_max_wobble_Li_of_strip_ne_half" discharges "s ≠ 0" and "s ≠ 1" from "hstrip"
    And "one_lt_max_wobble_Li_of_re_ne_half" applies "one_lt_wobble_Li_of_re_lt_half" to "s" or "1 - s"
    And it derives "1 < max (Wobble_Li s) (Wobble_Li (1 - s))"
    And "linarith" closes the contradiction to conclude "Wobble_0 s = 0"

  Scenario: End-to-end conditional closure with zero sorry
    When "riemann_invariance_42i_of_vonKoch" invokes:
      | step | declaration                                     | output                 |
      | 1    | dyadicPsiOscillation_of_vonKoch                 | hOsc                   |
      | 2    | riemann_invariance_42i_of_dyadic_psi_oscillation| calls ForcingProfile   |
      | 3    | riemann_invariance_42i_of_forcingProfile        | hPos                   |
      | 4    | riemann_invariance_42i_of_liCoeffPair_nonneg    | hLiBound               |
      | 5    | riemann_invariance_42i_of_le_one_max_wobble_Li  | Wobble_0 s = 0         |
    Then it proves "∀ s : ℂ, NontrivialZero s → Wobble_0 s = 0" with zero sorry
    And the only undischarged analytic inputs are "hK"/"hvk", "hBridge", and "hLiConverse"
