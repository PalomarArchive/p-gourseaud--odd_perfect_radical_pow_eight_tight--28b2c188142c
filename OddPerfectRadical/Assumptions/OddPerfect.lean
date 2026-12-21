module

public import Mathlib.NumberTheory.Divisors
public import OddPerfectRadical.Assumptions.Helpers

/-!
# Classical Odd Perfect Number Statements

Formal statements of the five classical theorems proved unconditionally in
`OddPerfectRadical.Assumptions.Proofs` (Euler, Sylvester, Touchard–Holdener,
and Acquaah–Konyagin).
-/

public section

namespace Assumptions

/-- **Euler's theorem (1747 / pub. 1849)** — Form of odd perfect numbers:
`N = p ^ α * m ^ 2` with `p` prime, `gcd(p, m) = 1`, `p ≡ 1 [MOD 4]`, and `α ≡ 1 [MOD 4]`. -/
abbrev EulerOddPerfectStmt : Prop :=
  ∀ n : ℕ, Odd n → Nat.Perfect n →
    ∃ p α m : ℕ, Nat.Prime p ∧ Nat.Coprime p m ∧ p % 4 = 1 ∧ α % 4 = 1 ∧ n = p ^ α * m ^ 2

class AssumeEulerOddPerfect : Prop where
  out : EulerOddPerfectStmt

/-- **Sylvester's theorem (1888)** — No odd perfect number is divisible by `105`. -/
abbrev SylvesterNotDvd105Stmt : Prop :=
  ∀ n : ℕ, Odd n → Nat.Perfect n → ¬ (105 ∣ n)

class AssumeSylvesterNotDvd105 : Prop where
  out : SylvesterNotDvd105Stmt

/-- **Sylvester's theorem (1888)** — Every odd perfect number has at least `5` distinct
prime factors (`ω(n) ≥ 5`). -/
abbrev SylvesterOmegaGeFiveStmt : Prop :=
  ∀ n : ℕ, Odd n → Nat.Perfect n → 5 ≤ omega n

class AssumeSylvesterOmegaGeFive : Prop where
  out : SylvesterOmegaGeFiveStmt

/-- **Touchard's (1953) / Holdener's (2002) theorem** — Every odd perfect number satisfies
`n ≡ 1 [MOD 12]` or `n ≡ 9 [MOD 36]`. -/
abbrev TouchardCongruenceStmt : Prop :=
  ∀ n : ℕ, Odd n → Nat.Perfect n → n % 12 = 1 ∨ n % 36 = 9

class AssumeTouchardCongruence : Prop where
  out : TouchardCongruenceStmt

/-- **Acquaah–Konyagin theorem (2012)** — The largest prime factor of an odd perfect
number satisfies `P₁(n) ^ 3 < 3 * n`. -/
abbrev AcquaahKonyaginUpperBoundStmt : Prop :=
  ∀ n : ℕ, Odd n → Nat.Perfect n → (nthLargestPrimeFactor n 1) ^ 3 < 3 * n

class AssumeAcquaahKonyaginUpperBound : Prop where
  out : AcquaahKonyaginUpperBoundStmt

end Assumptions
