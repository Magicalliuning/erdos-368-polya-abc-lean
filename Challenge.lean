module

public import Mathlib.RingTheory.Radical.Basic
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.MaxPrimeFac
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Palomar Challenge: Erdős Problem 368 (Pólya's Theorem) via the `abc` Conjecture
-/

@[expose] public section

namespace Erdos368Polya

open Filter UniqueFactorizationMonoid

def AbcStatement : Prop :=
  ∀ {ε : ℝ}, 0 < ε →
    ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
      c ≤ K * (radical (a * b * c) : ℕ) ^ (1 + ε)

def F (n : ℕ) : ℕ := (n * (n + 1)).maxPrimeFac

theorem erdos_368_variants_tendsto (hAbc : AbcStatement) :
    Tendsto F atTop atTop := by
  sorry

end Erdos368Polya

end
