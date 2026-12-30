module

public import Erdos368Polya.Upstream
public import Mathlib.Data.Nat.MaxPrimeFac
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Pólya's Theorem (`Erdos368.erdos_368.variants.tendsto`) via `abc`

Proves the exact statement of `Erdos368.erdos_368.variants.tendsto` from
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/368.lean`):
for `F n := (n * (n + 1)).maxPrimeFac`, `Tendsto F atTop atTop`,
directly from `AbcStatement` (`lsernau/abc-lean@6b1a33c1`, `Statements.abc`).
-/


@[expose] public section

namespace Erdos368Polya

open Filter UniqueFactorizationMonoid

/-- The largest prime factor of `n * (n + 1)`, matching `Erdos368.F` verbatim. -/
def F (n : ℕ) : ℕ := (n * (n + 1)).maxPrimeFac

/-- If every prime factor of `m > 0` divides `P > 0`, then `radical m ≤ P`. -/
theorem radical_le_of_prime_dvd {m P : ℕ} (hm : 0 < m) (hP : 0 < P)
    (h : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ P) : (radical m : ℕ) ≤ P := by
  have hdvd : m ∣ P ^ m := by
    rw [← Nat.factorization_le_iff_dvd hm.ne' (pow_ne_zero m hP.ne')]
    intro p
    by_cases hp : p ∈ m.primeFactors
    · obtain ⟨hp_prime, hp_dvd, _⟩ := Nat.mem_primeFactors.mp hp
      have hpP : p ∣ P := h p hp_prime hp_dvd
      have h1 : 1 ≤ P.factorization p := Nat.Prime.factorization_pos_of_dvd hp_prime hP.ne' hpP
      have h2 : m.factorization p ≤ m := by
        calc m.factorization p
            ≤ p ^ m.factorization p := (Nat.lt_pow_self hp_prime.one_lt).le
          _ ≤ m := Nat.le_of_dvd hm (Nat.ordProj_dvd m p)
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      nlinarith
    · have hzero : m.factorization p = 0 := by
        rw [← Nat.support_factorization] at hp
        exact Finsupp.notMem_support_iff.mp hp
      simp [hzero]
  have hr : radical m ∣ radical (P ^ m) := radical_dvd_radical hdvd (pow_ne_zero m hP.ne')
  rw [radical_pow P hm.ne'] at hr
  exact Nat.le_of_dvd hP (hr.trans radical_dvd_self)

/-- **Pólya's Theorem (`Erdos368.erdos_368.variants.tendsto`)**:
Assuming `AbcStatement` (`lsernau/abc-lean@6b1a33c1`), the largest prime factor `F n` of
`n * (n + 1)` tends to infinity as `n → ∞`. -/
theorem erdos_368_variants_tendsto (hAbc : AbcStatement) :
    Tendsto F atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  obtain ⟨K, hK⟩ := hAbc (ε := 1) zero_lt_one
  let P : ℕ := ∏ p ∈ (Finset.range (M + 1)).filter Nat.Prime, p
  have hP_pos : 0 < P :=
    Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  let K₀ : ℝ := max K 0
  let N : ℕ := max 1 (Nat.ceil (K₀ * ((P : ℝ) ^ 2)) + 1)
  refine ⟨N, fun n hn => ?_⟩
  by_contra hlt
  push Not at hlt
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_left _ _) hn)
  have hprod_pos : 0 < n * (n + 1) := Nat.mul_pos hn_pos (Nat.succ_pos n)
  have hrad_le : (radical (1 * n * (n + 1)) : ℕ) ≤ P := by
    rw [one_mul]
    refine radical_le_of_prime_dvd hprod_pos hP_pos fun p hp hpdvd => ?_
    have hp_le_F : p ≤ F n := Nat.le_maxPrimeFac hprod_pos.ne' hp hpdvd
    have hp_le_M : p ≤ M := le_trans hp_le_F hlt.le
    exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩)
  have habc_n := hK 1 n (n + 1) Nat.zero_lt_one hn_pos (Nat.coprime_one_left n) (by omega)
  have h12 : (1 : ℝ) + 1 = (2 : ℕ) := by norm_num
  rw [h12, Real.rpow_natCast] at habc_n
  have hrad_real : ((radical (1 * n * (n + 1)) : ℕ) : ℝ) ≤ (P : ℝ) := by exact_mod_cast hrad_le
  have hsq : ((radical (1 * n * (n + 1)) : ℕ) : ℝ) ^ 2 ≤ (P : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hrad_real 2
  have hbound : ((n + 1 : ℕ) : ℝ) ≤ K₀ * (P : ℝ) ^ 2 := by
    calc ((n + 1 : ℕ) : ℝ)
        ≤ K * ((radical (1 * n * (n + 1)) : ℕ) : ℝ) ^ 2 := habc_n
      _ ≤ K₀ * ((radical (1 * n * (n + 1)) : ℕ) : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left K 0) (sq_nonneg _)
      _ ≤ K₀ * (P : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsq (le_max_right K 0)
  have hN_gt : K₀ * (P : ℝ) ^ 2 < (N : ℝ) := by
    have h1 : K₀ * (P : ℝ) ^ 2 ≤ (Nat.ceil (K₀ * (P : ℝ) ^ 2) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (K₀ * (P : ℝ) ^ 2) + 1 ≤ N := le_max_right _ _
    have h3 : (Nat.ceil (K₀ * (P : ℝ) ^ 2) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast h2
    linarith
  have hN_le : (N : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (le_trans hn (Nat.le_succ n))
  linarith

end Erdos368Polya
end
