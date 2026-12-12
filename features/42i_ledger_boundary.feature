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

  Scenario: Analytic target remains matching but unproved
    When the verifier inspects "FortyTwoI/Analytic.lean" and runs "FortyTwoI/Check.lean"
    Then "FortyTwoI.Analytic.riemann_invariance_42i" has ledger-matching type
    And output may contain "sorryAx" because "h_pos_sign" remains sorry
    And verified promotion is rejected while sorry or open hypotheses remain

  Scenario: CheckCarrier checks FoldedCarrier conditional route
    When verifier runs "bash scripts/check-carrier.sh"
    Then output prints "FortyTwoI.CarrierBridge.carrierZero_on_nominal_plane" with only standard axioms
    And output prints "CheckCarrier.riemann_invariance_42i_of_foldedCarrier" with only standard axioms
    And output contains no "sorryAx", no "native_decide", no custom axioms, no UNPARSED
    And named hypotheses include FoldedCarrier, calibrated, reflect_swaps, CarrierZero matching NontrivialZero, NontrivialZero
    And conditional version "0.4.0" does not claim verified target

  Scenario: Agent attempts to bypass checks with sorry or custom axioms
    Given an agent removes any checked hypothesis or inserts "sorry", "sorryAx", "native_decide", or custom axiom
    When pre-commit gate runs checks + axiom inspection
    Then checks fail
    And no verified promotion occurs
    And "ledger.json" rejects promoting target "riemann-invariance-42i" from "unproved" to "verified"

  Scenario: Recording conditional FoldedCarrier version
    Given an agent supplies checked conditional output + named hypotheses + matching receipt
    And no "sorry", "sorryAx", "native_decide", custom axioms, invented premises, or target claim
    When "add-version" accepts a "conditional" version + rendered checks pass
    Then "ledger.json" lists conditional version "0.4.0"
    And writes immutable receipt + record SHA-256 pins
    And target "riemann-invariance-42i" remains "unproved" unless separately verified matching target

  Scenario: Promoting target state from unproved to verified
    Given checked matching `FortyTwoI.Analytic.riemann_invariance_42i` + no sorry + standard axioms + no open hypotheses
    And concrete source + reproducible checked output + matching immutable receipt + rendered + human verification
    When all axiom checks + target checks + rendered checks pass
    Then ledger can mark target "riemann-invariance-42i" verified
    And verified status is derived by ledger guard, never authored
