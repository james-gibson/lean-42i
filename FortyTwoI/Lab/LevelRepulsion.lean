import Mathlib
/-!
# Level repulsion — the nuclear sighting, and where the shadow collides

The pile's recurring finding (`exp/full-argument`: the collision is exact at the shape
layer and absent at the content layer) reappears in a third domain: the resonance levels
of heavy nuclei. There, spacings normalised by their mean follow a universal law
(Wigner–Dyson): levels *repel*, so exact degeneracies are avoided — a symptom the ledger
shares ("two atoms that land on the same pair raise instead of shadowing each other",
LEAD.md). This branch forces the analogy to collide, and it localises the collision at
the **floor**:

- the 42i mechanism is arithmetic — distance is a sum of weights, every weight a multiple
  of 4, so distinct distances are ≥ 4 apart; and content-collisions (`4 + 8 = 12`) are
  *witnessed*: the raise has real work, which is why it exists;
- the repulsion mechanism is continuous — modelled here by gaps `1 / 2^(n+1)`: always
  positive, yet below every bound. There is no floor, and a guard that can never fire
  witnesses nothing.

One normalised shadow (`shadow_shared`), two floors (`floors_differ`), and every
value-respecting lift from shadow to floor is refuted on the pair (`no_lift`). The shadow
recurs; its *meaning* flips polarity between the ledger and the spectrum — which is
`exp/two-places` ("the same shape is formal, not a transfer of proof content") at the
layer where spacings are arithmetic.
-/

namespace FortyTwoI.Lab.LevelRepulsion

/-! ## The shadow map -/

/-- A gap value as an unreduced integer pair; equality is cross-multiplication. -/
structure GapV where
  num : Nat
  den : Nat

/-- A spectrum: a sorted list of levels — a toy nucleus, or a ledger of distance records. -/
abbrev Spectrum := List Nat

/-- Consecutive spacings of a sorted spectrum. -/
def spacings (s : Spectrum) : List Nat :=
  (s.drop 1).zipWith (fun x y => x - y) (s.dropLast)

/-- The normalised spacings — each gap divided by the mean gap — kept as pairs. This is
the statistic nuclear spectroscopy reports as universal, and erasing the scale is exactly
what the normalisation does. -/
def normSpacings (s : Spectrum) : List GapV :=
  let g := spacings s
  g.map (fun x => ⟨x * g.length, g.foldl (· + ·) 0⟩)

/-- Equality of gap values, by cross-multiplication. -/
def gapEq (a b : GapV) : Bool := a.num * b.den == b.num * a.den

/-- Elementwise value-equality of two gap lists. -/
def allValuesEq : List GapV → List GapV → Bool
  | [], [] => true
  | a :: xs, b :: ys => gapEq a b && allValuesEq xs ys
  | _, _ => false

/-- Two spectra share a shadow when their normalised spacings agree value-by-value. -/
def sameShadow (A B : Spectrum) : Bool :=
  allValuesEq (normSpacings A) (normSpacings B)

/-- The floor: the least spacing. This is the datum a guard needs — and the shadow does
not carry it. -/
def minGap (s : Spectrum) : Nat :=
  let g := spacings s
  g.foldl (fun a b => if a ≤ b then a else b) g.head!

/-! ## The collision, witnessed -/

/-- The pair: `[0,2,4]` and `[0,5,10]` are the same statistic at different scales —
the exact shape of two nuclei whose normalised resonance spacings are indistinguishable. -/
theorem shadow_shared : sameShadow [0, 2, 4] [0, 5, 10] = true := by decide

/-- …and their floors differ. -/
theorem floors_differ : minGap [0, 2, 4] ≠ minGap [0, 5, 10] := by decide

/-- The collision in one conjunction: one shadow, two floors. -/
theorem collision_at_the_floor :
    sameShadow [0, 2, 4] [0, 5, 10] = true ∧
    minGap [0, 2, 4] = 2 ∧ minGap [0, 5, 10] = 5 :=
  ⟨by decide, by decide, by decide⟩

/-- No lift. A recovery of the floor from the shadow that respects the shadow's values is
refuted on the pair: one shadow would read `2` and `5`. Recovering the mechanism from the
statistic is a section of the shadow map, and the fibre has two points — the
anti-converse (`exp/anti-converse`) seen from the spectrum side. -/
theorem no_lift (f : List GapV → Nat)
    (hf : ∀ x y : List GapV, allValuesEq x y = true → f x = f y)
    (hA : f (normSpacings [0, 2, 4]) = 2)
    (hB : f (normSpacings [0, 5, 10]) = 5) :
    False := by
  have hzip : allValuesEq (normSpacings [0, 2, 4]) (normSpacings [0, 5, 10]) = true := by
    decide
  have h25 : (2 : Nat) = 5 := by rw [← hA, ← hB, hf _ _ hzip]
  omega

/-! ## The ledger side: a floor with work to do -/

/-- The 42i weight lattice: `docs/ocd/lattice.json`, including the fallback weight 4. -/
def weights : List Nat := [4, 8, 12, 12, 16, 16, 20, 20, 24, 24, 28, 32]

/-- The 42i distance of a failure record: the weighted sum. -/
def distance : List Nat → Nat
  | [] => 0
  | a :: t => a + distance t

/-- Divisible by the gcd of the weight table. -/
def Div4 (n : Nat) : Prop := ∃ q, n = 4 * q

theorem div4_add : Div4 a → Div4 b → Div4 (a + b) := by
  rintro ⟨q₁, rfl⟩ ⟨q₂, rfl⟩
  exact ⟨q₁ + q₂, by ring⟩

theorem weights_mod : ∀ w ∈ weights, w % 4 = 0 := by decide

theorem weight_div4 (w : Nat) (hw : w ∈ weights) : Div4 w := by
  have h := weights_mod w hw
  refine ⟨w / 4, ?_⟩
  omega

/-- Every honest distance is a multiple of the gcd. -/
theorem distance_div4 : ∀ c, (∀ w ∈ c, w ∈ weights) → Div4 (distance c)
  | [], _ => ⟨0, rfl⟩
  | a :: t, h =>
      div4_add (weight_div4 a (h a (List.Mem.head t)))
        (distance_div4 t (fun w wm => h w (List.Mem.tail a wm)))

/-- `lattice_floor`: distinct 42i distances are at least 4 apart. Repulsion by arithmetic —
a hard floor decided by the weight table, not by the density of a law. -/
theorem lattice_floor {d₁ d₂ : Nat} (h₁ : Div4 d₁) (h₂ : Div4 d₂) (hne : d₁ ≠ d₂) :
    4 ≤ max d₁ d₂ - min d₁ d₂ := by
  rcases h₁ with ⟨q₁, rfl⟩
  rcases h₂ with ⟨q₂, rfl⟩
  omega

/-- `guard_fires`: distinct content, one distance. The raise exists because the collision
is possible — a witness, not an assumption. -/
theorem guard_fires :
    ∃ c₁ c₂ : List Nat, c₁ ≠ c₂ ∧ distance c₁ = distance c₂ ∧
      (∀ w ∈ c₁, w ∈ weights) ∧ (∀ w ∈ c₂, w ∈ weights) := by
  refine ⟨[4, 8], [12], ?_, ?_, ?_, ?_⟩ <;> decide

/-! ## The spectrum side: repulsion with no floor -/

/-- The repulsion model: gaps `1 / 2^(n+1)`. Positive — never a collision; but below every
bound — never a floor. The vanishing of the GOE density at 0 is the measure-theoretic
refinement of the same clause. -/
def repelGap (n : Nat) : GapV := ⟨1, 2 ^ (n + 1)⟩

/-- Ordering of gap values, by cross-multiplication. -/
def gapLtP (a b : GapV) : Prop := a.num * b.den < b.num * a.den

/-- `repels`: model gaps never reach zero. -/
theorem repels (n : Nat) : 0 < (repelGap n).num ∧ 0 < (repelGap n).den := by
  simp only [repelGap]
  exact ⟨Nat.one_pos, Nat.pow_pos (by decide)⟩

/-- `2 ^ (k+2)` outruns `k` — proved by induction so no Archimedean instance is needed. -/
theorem two_pow_gt : ∀ k : Nat, k < 2 ^ (k + 2) := by
  intro k
  induction k with
  | zero => decide
  | succ n ih =>
      have hA : (n : Nat) + 1 ≤ 2 ^ (n + 2) := Nat.succ_le_of_lt ih
      have hP : 0 < 2 ^ (n + 2) := Nat.pow_pos (by decide)
      have h2 : 2 ^ (n + 2) + 2 ^ (n + 2) = 2 ^ (n + 3) := by
        rw [← Nat.mul_two (2 ^ (n + 2)), ← Nat.pow_succ]
      exact Nat.lt_of_le_of_lt hA (by rw [← h2]; exact Nat.lt_add_of_pos_left hP)

/-- `no_uniform_gap`: the model's gaps fall below any positive bound. Opposite clauses —
this and `lattice_floor` cannot both hold of one mechanism; that is where the shadow
collides. -/
theorem no_uniform_gap (ε : GapV) (hnum : 0 < ε.num) (_hden : 0 < ε.den) :
    ∃ n : Nat, gapLtP (repelGap n) ε := by
  refine ⟨ε.den + 1, ?_⟩
  dsimp only [gapLtP, repelGap]
  rw [Nat.one_mul]
  -- goal: ε.den < ε.num * 2 ^ (ε.den + 1 + 1)
  have hP : ε.den < 2 ^ (ε.den + 2) := two_pow_gt ε.den
  have hle : 2 ^ (ε.den + 2) ≤ ε.num * 2 ^ (ε.den + 2) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hnum
    rw [hk, Nat.add_mul, Nat.one_mul]
    exact Nat.le_add_left _ _
  exact Nat.lt_of_lt_of_le hP hle

end FortyTwoI.Lab.LevelRepulsion
