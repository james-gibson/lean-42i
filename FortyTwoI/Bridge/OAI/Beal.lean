-- Adapted to 42i's version (Lean 4.36.0, Mathlib fc4f59e5) from
-- openai/math@main `lean/ComparatorChallenges/Beal.lean` (Apache-2.0, OpenAI;
-- original Formal Conjectures header retained), declaring
-- `BealConjecture.beal_conjecture` (family 385, "Beal's conjecture and primes
-- of order three", Dec 14 2026). Final sorry replaced by a def carrying the
-- exact statement; zero sorry, standard axioms. Statement bridge for
-- adversarial testing of 42i; NOT a proof of Beal's conjecture, NO priority claim.

/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

This file was modified.
-/
import Mathlib

namespace BealConjecture

def bealConjecture : Prop := ∀ {A B C x y z : ℕ},
    A ≠ 0 → B ≠ 0 → C ≠ 0 → 2 < x → 2 < y → 2 < z →
    A^x + B^y = C^z → 1 < Finset.gcd {A, B, C} id

def beal_conjecture_Statement : Prop := bealConjecture

end BealConjecture
