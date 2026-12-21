module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import OddPerfectRadical.Assumptions.OddPerfect
public import OddPerfectRadical.Strategy.CanonicalForm
public import OddPerfectRadical.Strategy.RadicalAndSpoofTrack

/-!
# Unconditional `α = 1` Euler-Prime Generator and Dris Window Statements
-/

public section

namespace Strategy

open ArithmeticFunction Assumptions Finset Polynomial
open scoped sigma

/-- Uniqueness of the generating prime `q₀ ∈ P.m.primeFactors` such that
`P.p ∣ σ 1 (q₀ ^ (2 * v_{q₀}(m)))` when `α = 1`. -/
abbrev GoalAlphaOneUniqueEulerGeneratorStmt : Prop :=
  ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
    P.α = 1 →
      ∃ q₀ ∈ P.m.primeFactors,
        P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
        (∀ q ∈ P.m.primeFactors, P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)) → q = q₀) ∧
        ¬ (P.p ^ 2 ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) ∧
        2 * P.p < 3 * q₀ ^ (2 * P.m.factorization q₀) ∧
        (∀ q ∈ P.m.primeFactors, q ≠ q₀ → σ 1 (q ^ (2 * P.m.factorization q)) ∣ P.index) ∧
        ∃ c ∈ (2 * P.m.factorization q₀ + 1).divisors,
          3 ≤ c ∧ (P.p : ℤ) ∣ (Polynomial.cyclotomic c ℤ).eval (q₀ : ℤ) ∧
          (P.p % c = 1 ∨ (P.p ∣ c ∧ ∀ p' ∈ c.primeFactors, p' ≤ P.p))

class GoalAlphaOneUniqueEulerGenerator : Prop where
  out : GoalAlphaOneUniqueEulerGeneratorStmt

/-- Tightening of the Dris window for `α = 1` from Acquaah–Konyagin. -/
abbrev GoalAlphaOneDrisWindowStmt : Prop :=
  AcquaahKonyaginUpperBoundStmt →
    ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 →
        P.v < P.u ∧
        4 * P.s * P.v ^ 2 ≤ 3 * P.s * P.u ^ 2 + 3 ∧
        2 * P.p < 3 * P.index + 2

class GoalAlphaOneDrisWindow : Prop where
  out : GoalAlphaOneDrisWindowStmt

end Strategy
