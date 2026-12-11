-- No imports needed.

/-!
Nodes one and two verify node three by **predicting** what it should do. That is
conformance testing: the pair holds a model, node three is the system under test,
and the check is agreement between the prediction and the observation.

Three consequences, and one that makes the shifted phase load-bearing.

1. Two models that differ anywhere cannot both be satisfied by any behaviour. So
   the pair can catch **each other** before the act — that is the real value of
   two verifiers.
2. If they agree everywhere, they are one check, not two.
3. A wrong model verifies a wrong behaviour: conformance says nothing about the
   model. The trio's oracle is unchecked, which is the regress every predictive
   scheme has.

The shift makes the prediction a *pre-commitment*: published before node three
acts, it cannot be retrofitted afterwards. That is what turns agreement into
evidence rather than a story told after the fact.
-/

namespace PrepPredict

/-- The pair's model of node three. -/
abbrev Model := Bool → Bool

/-- What actually happened. -/
abbrev Behaviour := Bool → Bool

/-- The independent specification the model may or may not match. -/
abbrev Spec := Bool → Bool

/-- Verification by prediction: the model and the behaviour agree everywhere. -/
def Verified (model : Model) (actual : Behaviour) : Prop := ∀ i, model i = actual i

/-- Correctness: the behaviour matches a specification the verifiers did not write. -/
def Correct (actual : Behaviour) (spec : Spec) : Prop := ∀ i, actual i = spec i

/-- Two verifiers whose models differ anywhere can never both be satisfied. This
    is the pair's real power: they detect each other's faults before the act. -/
theorem contradictory_models_verify_nothing (m₁ m₂ : Model)
    (h : ∃ i, m₁ i ≠ m₂ i) :
    ¬ ∃ actual : Behaviour, Verified m₁ actual ∧ Verified m₂ actual := by
  rintro ⟨actual, h₁, h₂⟩
  obtain ⟨i, hi⟩ := h
  exact hi (by rw [h₁ i, h₂ i])

/-- When the models agree, the second verifier adds nothing: it is one check. -/
theorem agreeing_models_are_one_check (m₁ m₂ : Model) (h : m₁ = m₂)
    (actual : Behaviour) :
    Verified m₁ actual ↔ Verified m₂ actual := by
  rw [h]

/-- A wrong model verifies a wrong behaviour. Conformance is not correctness. -/
theorem a_wrong_model_verifies_a_wrong_behavior :
    ∃ model actual spec : Bool → Bool,
      Verified model actual ∧ ¬ Correct actual spec := by
  refine ⟨fun _ => true, fun _ => true, fun _ => false, ?_, ?_⟩
  · intro _; rfl
  · intro h
    have := h true
    exact Bool.noConfusion this

end PrepPredict
