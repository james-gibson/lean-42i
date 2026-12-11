-- Falsification test: the anchor theorem is a property of `Option Empty`
-- (a one-inhabitant type), not of the transition. Give the ordinal real
-- constructors and the same theorem becomes false.

inductive GroundOrdinal where
  | null
  | witnessNull
  deriving DecidableEq, Repr

abbrev Null := GroundOrdinal
def nullExists : Null := .null

structure S where
  anchor : Null

-- The snippet's transition is the identity on the anchor.
def rotatePi (s : S) : S := s

-- Snippet claim: `(rotatePi s).anchor = nullExists` for every `s`.
theorem counterexample : (rotatePi ⟨.witnessNull⟩).anchor ≠ nullExists := by
  decide
