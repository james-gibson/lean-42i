# Wobble Wave Pipeline and Reverse-RH Resonance verification.
#
# Shared vocabulary (documentation only: the canon hashes step lines, never
# comments or a Background):
#   Wobble s            = |s.re - 1 / 2|
#   defaultMarginVector = [2, pi, 49 * exp 1]
#   wobbleMargin        = 2 * pi * 49 * exp 1
#   abundance n         = sigma n / n
#   survivor n          = product over p | n of (1 - 1 / p)
#   primorial ps        = product of the primes in ps
#   invZeta2Product ps  = product over p in ps of (1 - 1 / p ^ 2)

Feature: Wobble Wave Pipeline and Reverse-RH Resonance Verification
  As a formal verification author for the 42i Lean 4 ledger
  I want deterministic behavioral specifications for quadrature closure, 100-prime primorial recurrences, the [2, pi, 49 * exp 1] wobble margin, and reverse-RH resonance bounds
  So that every invariant and contrapositive proof obligation in FortyTwoI/WobbleWavePipeline.lean can be tested without unverified axioms

  Rule: Quadrature Closure and Horizontal Mirror Collapse
    Scenario: Gaussian ramification of p = 2 closes across two half-turns
      When evaluating the complex Gaussian prime factorization of 2
      Then "(2 : ℂ)" equals "-Complex.I * (1 + Complex.I) ^ 2"
      And a full phase rotation "Complex.exp (2 * Real.pi * Complex.I)" equals "1"

    Scenario: Horizontal mirror pairs collapse onto a single coordinate on the critical line
      Given a complex coordinate "s" and its horizontal mirror "1 - starRingEnd ℂ s"
      When the horizontal mirror is applied to the coordinate
      Then "s = 1 - starRingEnd ℂ s" holds if and only if "Wobble s = 0"
      And the Euclidean mirror separation "‖s - (1 - starRingEnd ℂ s)‖" equals "2 * Wobble s"

  Rule: Primorial Recurrence and 100-Prime Chain Invariance
    Scenario: Rank-1 multiplicative updates hold for fresh coprime primes
      Given a nonzero natural number "n" and a prime "p" coprime to "n"
      When "n" is multiplied by "p"
      Then "sigma (n * p)" equals "sigma n * (p + 1)"
      And "abundance (n * p)" equals "abundance n * (1 + 1 / p)"
      And "survivor (n * p)" equals "survivor n * (1 - 1 / p)"

    # Exact rational abundance milestones:
    #   Primorial | Added Prime | Exact Rational Abundance
    #   2         | 2           | 3 / 2
    #   6         | 3           | 2
    #   30        | 5           | 12 / 5
    #   210       | 7           | 96 / 35
    #   2310      | 11          | 1152 / 385
    Scenario: Initial primorial chain through 2, 3, 5, 7, and 11 yields exact rational abundance milestones
      When evaluating "abundance" across the initial primorial chain
      Then abundance of primorial [2] is 3 / 2
      And abundance of primorial [2, 3] is 2
      And abundance of primorial [2, 3, 5] is 12 / 5
      And abundance of primorial [2, 3, 5, 7] is 96 / 35
      And abundance of primorial [2, 3, 5, 7, 11] is 1152 / 385

    Scenario: Pairing abundance and survivor density recovers the partial Euler product for 6 / pi ^ 2
      Given any list "ps" of pairwise distinct primes
      When multiplying "abundance (primorial ps)" by "survivor (primorial ps)"
      Then the product equals "invZeta2Product ps"
      And "invZeta2Product ps" is the product over p in ps of (1 - 1 / p ^ 2)
      And appending a fresh prime strictly decreases "invZeta2Product" toward "(riemannZeta 2)⁻¹ = 6 / Real.pi ^ 2"

    Scenario: Forward and reversed prime lists cancel net directional drift across milestones
      Given the ascending list "first100Primes" of 100 primes from 2 to 541
      And its descending counterpart "first100PrimesRev = first100Primes.reverse"
      When generating forward and reverse prefix pairs at lengths 5, 10, 25, 50 and 100
      Then "invZeta2Product fwd - invZeta2Product fwd.reverse" equals "0" for every milestone pair
      And "primorial first100PrimesRev" equals "primorial first100Primes"

    Scenario: Trivial-zero archimedean smoothing margin remains strictly positive
      Given a real evaluation point "x > 1" and truncation bound "M ≥ 1"
      When summing "x ^ (-2 * m) / (2 * m)" for "m" from 1 to "M"
      Then "trivialZeroMargin x M" is strictly greater than "0"

  Rule: Robin's 7! = 5040 Split Criterion
    Scenario: Finite exception window is isolated below 7! = 5040
      Given Robin's ceiling function "robinCeiling eulerGamma n = exp eulerGamma * n * log (log n)"
      When evaluating "RobinSplitCriterion eulerGamma"
      Then the inequality "sigma n < robinCeiling eulerGamma n" is scoped strictly to "n > Nat.factorial 7"

  Rule: Wobble Wave Modulation and [2, pi, 49 * exp 1] Margin Containment
    Scenario: Every non-trivial zero inside the critical strip fits strictly within the [2, pi, 49 * exp 1] wobble margin
      Given a complex number "s" with "0 < s.re" and "s.re < 1"
      When computing "normalizedWobble defaultMarginVector s"
      Then "normalizedWobble defaultMarginVector s" is strictly less than "1"

    Scenario: Projected zero wave decomposes into reference carrier and transverse wobble wave
      Given a complex coordinate "s" with "1 / 2 ≤ s.re" and log-position "u : ℝ"
      When projecting "Complex.exp (s * u)"
      Then it equals "referenceWave s u * wobbleWave s u"
      And "referenceWave s u = Complex.exp ((1 / 2 + s.im * I) * u)"
      And "wobbleWave s u = Real.exp (Wobble s * u)"

    Scenario: Transverse wobble wave flattens onto the reference line iff normalized wobble is zero
      Given any log-position "u > 0"
      When the transverse wobble wave is evaluated at "u"
      Then "wobbleWave s u = 1" holds if and only if "normalizedWobble defaultMarginVector s = 0"
      And for any "u ≠ 0", "mirrorWobbleEnvelope s u = cosh (Wobble s * u) = 1" holds if and only if "Wobble s = 0"
      And if all nontrivial zeros have "normalizedWobble defaultMarginVector s = 0", then "riemann_invariance_42i" holds

  Rule: Reverse-RH Resonance Bounds and Contrapositive Trigger
    Scenario: Off-line resonance spikes eventually dominate von Koch's upper envelope
      Given positive constants "C > 0", "c > 0", and "δ > 0"
      When comparing the two bounds as "x" grows
      Then there exists a threshold "X ≥ 2" such that for all "x ≥ X", "C * Real.sqrt x * (Real.log x) ^ 2" is strictly less than "c * x ^ (1 / 2 + δ)"

    Scenario: Prime-side von Koch bound plus OffLineResonanceSpike forces zero wobble via contradiction
      Given a "PrimeResonanceModel M" satisfying "OffLineResonanceSpike M"
      And a prime-side upper bound "∃ C > 0, ∀ x ≥ 2, |M.psiError x| ≤ C * Real.sqrt x * (Real.log x) ^ 2"
      When proving "∀ s, M.isNontrivialZero s → Wobble s = 0" by contradiction ("by_contra")
      Then assuming "Wobble s > 0" produces an "x ≥ X₀" where lower and upper bounds contradict
      And "riemann_invariance_42i M.isNontrivialZero" follows unconditionally
