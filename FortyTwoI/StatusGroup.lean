import FortyTwoI.TruthStatus
import FortyTwoI.TickRotation


/-!
# Claim-plane status group (`0.19.0`)

The four 42i statuses form a commutative group under `mul`:

- associativity;
- commutativity;
- `verifiedTrue` is the identity;
- every status has an inverse.

This upgrades the 0.16.0 multiplication table from a table to a group. It is a
finite claim-plane algebra target, independent of ζ and RH. No analytic bridge
is discharged; the repo-wide `H_bridge` hypothesis in `Analytic` remains (there is no `sorry`: `h_pos_sign` takes it as an argument).
-/

namespace FortyTwoI.StatusGroup

open FortyTwoI.TruthStatus
open FortyTwoI.TickRotation

theorem claim_plane_status_group :
    (∀ a b c : Status,
      mul (mul a b) c = mul a (mul b c)) ∧
    (∀ a b : Status, mul a b = mul b a) ∧
    (∀ a : Status, mul .verifiedTrue a = a) ∧
    (∀ a : Status, ∃ b : Status, mul a b = .verifiedTrue) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c
    cases a <;> cases b <;> cases c <;> rfl
  · intro a b
    cases a <;> cases b <;> rfl
  · intro a
    cases a <;> rfl
  · intro a
    cases a
    · exact ⟨.verifiedTrue, rfl⟩
    · exact ⟨.presumedFalse, rfl⟩
    · exact ⟨.verifiedFalse, rfl⟩
    · exact ⟨.presumedTrue, rfl⟩

end FortyTwoI.StatusGroup
