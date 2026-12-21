module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.NumberTheory.Divisors

public section

/-!
# Advertised Statements — Explicit 5/8 Radical Bound for Perfect Numbers

This is the small, trusted statement surface a mathematical reader should audit.
All three statements use exclusively standard Mathlib definitions
(`Nat.Perfect`, `Odd`, `Nat.primeFactors`, `Finset.prod`), with no custom
auxiliary definitions and no external hypotheses.
-/

/-- Every odd perfect number `n` satisfies `2621440 * rad(n) ^ 8 < n ^ 5`, where
`rad(n) = ∏ p ∈ n.primeFactors, p`. -/
theorem OddPerfectRadical.odd_perfect_radical_pow_eight
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    2621440 * (∏ p ∈ n.primeFactors, p) ^ 8 < n ^ 5 := by
  sorry

/-- Every perfect number `n > 33550336` (even or odd) satisfies
`2 ^ 21 * rad(n) ^ 8 < n ^ 5`. -/
theorem OddPerfectRadical.perfect_radical_pow_eight
    (n : ℕ) (hperf : Nat.Perfect n) (hn : 33550336 < n) :
    2 ^ 21 * (∏ p ∈ n.primeFactors, p) ^ 8 < n ^ 5 := by
  sorry

/-- Sharpness of the threshold `33550336` and near-optimality of the constant
`2 ^ 21 = 2097152`: `33550336` is perfect and fails `2 ^ 21 * rad(n) ^ 8 < n ^ 5`
(so the lower threshold `33550336 < n` is sharp for `2 ^ 21`), while the next
perfect number `8589869056` satisfies
`2097200 * rad(n) ^ 8 < n ^ 5 < 2097201 * rad(n) ^ 8`, ruling out any integer
coefficient `≥ 2097201` (leaving `2 ^ 21 = 2097152` near-optimal). -/
theorem OddPerfectRadical.perfect_radical_pow_eight_sharpness :
    (Nat.Perfect 33550336 ∧
      33550336 ^ 5 < 2 ^ 21 * (∏ p ∈ (33550336 : ℕ).primeFactors, p) ^ 8) ∧
    (Nat.Perfect 8589869056 ∧
      2097200 * (∏ p ∈ (8589869056 : ℕ).primeFactors, p) ^ 8 < 8589869056 ^ 5 ∧
      8589869056 ^ 5 < 2097201 * (∏ p ∈ (8589869056 : ℕ).primeFactors, p) ^ 8) := by
  sorry
