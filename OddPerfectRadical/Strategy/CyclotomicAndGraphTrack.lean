module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import OddPerfectRadical.Assumptions.OddPerfect
public import OddPerfectRadical.Strategy.CanonicalForm

/-!
# Cyclotomic Factorization, Bang–Zsigmondy, and Directed Prime-Factor Graph `G(N)`
-/

public section

namespace Strategy

open ArithmeticFunction Assumptions Finset Polynomial
open scoped sigma

/-- Edge of the directed prime-factor graph `G(n)`: `q → r` if `q, r ∈ n.primeFactors`
and `r ∣ σ 1 (q ^ n.factorization q)`. -/
@[expose] def primeFactorGraphEdge (n q r : ℕ) : Prop :=
  q ∈ n.primeFactors ∧ r ∈ n.primeFactors ∧ r ∣ σ 1 (q ^ n.factorization q)

/-- Cyclotomic factorization of `σ 1 (q ^ e)` in `ℤ`:
`σ 1 (q ^ e) = ∏_{d ∣ (e + 1), d > 1} Φ_d(q)`. -/
abbrev GoalCyclotomicSigmaFactorizationStmt : Prop :=
  ∀ (q e : ℕ), Nat.Prime q →
    (σ 1 (q ^ e) : ℤ) =
      ∏ d ∈ (e + 1).divisors.erase 1, (Polynomial.cyclotomic d ℤ).eval (q : ℤ)

class GoalCyclotomicSigmaFactorization : Prop where
  out : GoalCyclotomicSigmaFactorizationStmt

/-- Closure of the directed graph `G(n)`. -/
abbrev GoalGraphClosureStmt : Prop :=
  ∀ (n q r : ℕ), Odd n → Nat.Perfect n → q ∈ n.primeFactors →
    Nat.Prime r → Odd r → r ∣ σ 1 (q ^ n.factorization q) →
    primeFactorGraphEdge n q r

class GoalGraphClosure : Prop where
  out : GoalGraphClosureStmt

/-- Bang–Zsigmondy congruence property of primitive prime divisors of `Φ_d(q)`. -/
abbrev GoalZsigmondyPrimitiveDivisorStmt : Prop :=
  ∀ (q d : ℕ), Nat.Prime q → Odd q → 3 ≤ d →
    ∃ r : ℕ, Nat.Prime r ∧ (r : ℤ) ∣ (Polynomial.cyclotomic d ℤ).eval (q : ℤ) ∧ r % d = 1

class GoalZsigmondyPrimitiveDivisor : Prop where
  out : GoalZsigmondyPrimitiveDivisorStmt

end Strategy
