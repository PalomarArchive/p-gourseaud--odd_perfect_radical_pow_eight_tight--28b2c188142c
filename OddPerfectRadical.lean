module

public import OddPerfectRadical.Strategy.Proofs.RadicalRegimeTight

/-!
# Explicit 5/8 Radical Bound for Perfect Numbers

Root library module for the standalone unconditional proof of the explicit `5/8`
radical bounds on perfect numbers:

- For every odd perfect number `n`: `2621440 * rad(n) ^ 8 < n ^ 5`.
- For every perfect number `n > 33550336` (even or odd): `2 ^ 21 * rad(n) ^ 8 < n ^ 5`.
- Threshold sharpness witness at `33550336` (fails the bound) and near-optimality
  witness at `8589869056` (`2097200 * rad(n) ^ 8 < n ^ 5 < 2097201 * rad(n) ^ 8`,
  ruling out any integer coefficient `≥ 2097201`).

The advertised theorem statements live in `Challenge.lean` and are connected to
their proofs in `Solution.lean` for `lake comparator` verification.
-/

public section

namespace OddPerfectRadical.Internal

theorem odd_perfect_radical_pow_eight_proof
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    2621440 * (∏ p ∈ n.primeFactors, p) ^ 8 < n ^ 5 :=
  (Strategy.Proofs.odd_perfect_radical_pow_eight_tight_v4 n hodd hperf).1

theorem perfect_radical_pow_eight_proof
    (n : ℕ) (hperf : Nat.Perfect n) (hn : 33550336 < n) :
    2 ^ 21 * (∏ p ∈ n.primeFactors, p) ^ 8 < n ^ 5 :=
  Strategy.Proofs.perfect_radical_pow_eight_tight_v4_all_perfect.2.2.1 n hperf hn

theorem perfect_radical_pow_eight_sharpness_proof :
    (Nat.Perfect 33550336 ∧
      33550336 ^ 5 < 2 ^ 21 * (∏ p ∈ (33550336 : ℕ).primeFactors, p) ^ 8) ∧
    (Nat.Perfect 8589869056 ∧
      2097200 * (∏ p ∈ (8589869056 : ℕ).primeFactors, p) ^ 8 < 8589869056 ^ 5 ∧
      8589869056 ^ 5 < 2097201 * (∏ p ∈ (8589869056 : ℕ).primeFactors, p) ^ 8) := by
  have h := Strategy.Proofs.perfect_radical_pow_eight_tight_v4_all_perfect
  obtain ⟨h33_perf, _, _, h33_ub⟩ := h.2.2.2.1
  obtain ⟨h85_perf, _, h85_lb, h85_ub, _, _⟩ := h.2.2.2.2
  refine ⟨⟨h33_perf, ?_⟩, ⟨h85_perf, h85_lb, h85_ub⟩⟩
  exact lt_of_lt_of_le h33_ub (Nat.mul_le_mul_right _ (by decide : 8196 ≤ 2 ^ 21))

end OddPerfectRadical.Internal
