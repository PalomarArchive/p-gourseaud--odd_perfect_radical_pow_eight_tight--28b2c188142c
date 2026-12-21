module

public import OddPerfectRadical.Strategy.CanonicalForm

/-!
# Euler Exponent Statements (`α ≥ 5`, `s = 1`)
-/

public section

namespace Strategy

/-- No odd perfect number simultaneously has `α ≥ 5` and `s = 1`. -/
abbrev GoalNoOddPerfectAlphaGeFiveSquarefreeOneStmt : Prop :=
  ∀ (n : ℕ) (P : OddPerfectParams n), 5 ≤ P.α → P.s ≠ 1

class GoalNoOddPerfectAlphaGeFiveSquarefreeOne : Prop where
  out : GoalNoOddPerfectAlphaGeFiveSquarefreeOneStmt

end Strategy
