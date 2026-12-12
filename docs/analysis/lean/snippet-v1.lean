-- 1. Pure Absence (`Empty`) vs. Instantiated Anchor (`Option Empty`)
abbrev Null := Option Empty

def nullExists : Null := none

-- 2. Phase Orientation (0 vs π flip)
inductive Phase where
  | forward  -- [null, null exists, 0 > 1] (Proactive / Potential-driven)
  | reversed -- [null exists, null, 0 < 1] (Reactive / Unit-driven)
  deriving Repr, DecidableEq

-- 3. Structural Priority decoupled from Nat arithmetic
def structuralPriority : Phase → Prop
  | .forward  => True  -- 0 ≻ 1 holds structurally
  | .reversed => False -- Reverts to standard 0 < 1

-- 4. Stateful Operational Anchor
structure OperationalAnchor where
  anchor : Null
  phase  : Phase
  tick   : Nat
  deriving Repr

-- Initial state at t = 0: "null exists" anchors the forward phase
def initAnchor : OperationalAnchor :=
  { anchor := nullExists, phase := .forward, tick := 0 }

-- 5. π-Rotation Tick Transition (Flips phase, preserves the addressable anchor)
def rotatePi (s : OperationalAnchor) : OperationalAnchor :=
  { anchor := s.anchor
  , phase  := match s.phase with
      | .forward  => .reversed
      | .reversed => .forward
  , tick   := s.tick + 1 }

-- 6. Verified Invariants (Zero `sorry`)
theorem anchor_invariant (s : OperationalAnchor) :
    (rotatePi s).anchor = nullExists := by
  cases s with
  | mk anchor phase tick =>
    cases anchor with
    | none => rfl
    | some e => exact Empty.elim e

theorem double_rotation_restores_phase (s : OperationalAnchor) :
    (rotatePi (rotatePi s)).phase = s.phase := by
  cases s with
  | mk anchor phase tick =>
    cases phase <;> rfl
