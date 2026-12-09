Feature: 42i Lean 4 Zero-Sorry Boundary and Ledger Receipt Integrity
  As the 42i verification pipeline
  I want strict separation between the nominal plane algebra and the conditional analytic bridge
  So that agents cannot introduce sorryAx, custom axioms, or circular target edits

  Background:
    Given the Lean toolchain is pinned to "leanprover/lean4:v4.36.0"
    And the nominal plane module is "FortyTwoI/Plane.lean"
    And the discrete bridge module is "FortyTwoI/CarrierBridge.lean"
    And the analytic interface module is "FortyTwoI/Analytic.lean"

  Scenario: Plane and discrete carrier modules compile unconditionally
    When an agent submits changes to "FortyTwoI/Plane.lean" or "FortyTwoI/CarrierBridge.lean"
    Then "lake build FortyTwoI.Plane FortyTwoI.CarrierBridge" exits with status 0
    And "#print axioms FortyTwoI.Plane.onNominalPlane_of_balanced" contains only standard axioms:
      | axiom        |
      | propext      |
      | Classical.choice |
      | Quot.sound   |
    And "#print axioms FortyTwoI.CarrierBridge.carrierZero_on_nominal_plane" does not contain "sorryAx"

  Scenario: Analytic bridge preserves the conditional target signature
    When the verifier inspects "FortyTwoI/Analytic.lean"
    Then "FortyTwoI.Analytic.riemann_invariance_42i" has exact type:
      """
      Is42iBalanced NontrivialZero → ∀ s : ℂ, NontrivialZero s → OnNominalPlane s
      """
    And "#print axioms FortyTwoI.Analytic.riemann_invariance_42i" does not contain "sorryAx"
    And the ledger entry state for this version is recorded as "conditional"

  Scenario: Agent attempts to bypass the analytic bridge with sorry or custom axioms
    Given an agent modifies "FortyTwoI/Analytic.lean" to remove the "h_bridge" parameter
    When the pre-commit gate runs "lake build" and axiom inspection
    Then the check fails if "sorryAx" appears in "#print axioms FortyTwoI.Analytic.riemann_invariance_42i"
    And the check fails if any non-standard axiom is declared
    And "ledger.json" rejects promoting the target "riemann-invariance-42i" from "unproved" to "verified"

  Scenario: Promoting target state from unproved to verified
    Given an agent supplies a concrete "FoldedCarrier" instance "zetaCarrier"
    And a zero-sorry proof that "∀ s : ℂ, NontrivialZero s ↔ CarrierZero zetaCarrier s"
    When all axiom checks pass with zero "sorryAx" across the dependency graph
    Then "ledger.json" updates target "riemann-invariance-42i" state to "verified"
    And writes the SHA-256 receipt to "receipts/<version>.json"
