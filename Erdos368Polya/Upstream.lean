module

public import Mathlib.RingTheory.Radical.Basic
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Upstream `abc` Statement for Erdős Problem 368 (`Polya.lean`)

Verbatim reproduction of the MIT-verified (`https://math.mit.edu/~drew/abc-lean/`)
`abc` conjecture declaration `Statements.abc` from `lsernau/abc-lean`
(`6b1a33c1a32933e35fb9584b09ac00f74f4eea16`).
-/


@[expose] public section

namespace Erdos368Polya

open UniqueFactorizationMonoid

/-- Verbatim signature of `Statements.abc` from `lsernau/abc-lean@6b1a33c1`. -/
def AbcStatement : Prop :=
  ∀ {ε : ℝ}, 0 < ε →
    ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
      c ≤ K * (radical (a * b * c) : ℕ) ^ (1 + ε)

end Erdos368Polya
end
