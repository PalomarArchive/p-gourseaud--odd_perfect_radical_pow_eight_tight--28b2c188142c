module

public import OddPerfectRadical

public section

/-!
# Proved Solution — Explicit 5/8 Radical Bound for Perfect Numbers

Connects the three statements in `Challenge.lean` to their complete,
unconditional proofs in `OddPerfectRadical`. `lake comparator` checks that each
declaration below matches `Challenge.lean` identically and uses only the
permitted standard axioms `[propext, Quot.sound, Classical.choice]`.
-/

theorem OddPerfectRadical.odd_perfect_radical_pow_eight
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    2621440 * (∏ p ∈ n.primeFactors, p) ^ 8 < n ^ 5 :=
  OddPerfectRadical.Internal.odd_perfect_radical_pow_eight_proof n hodd hperf

theorem OddPerfectRadical.perfect_radical_pow_eight
    (n : ℕ) (hperf : Nat.Perfect n) (hn : 33550336 < n) :
    2 ^ 21 * (∏ p ∈ n.primeFactors, p) ^ 8 < n ^ 5 :=
  OddPerfectRadical.Internal.perfect_radical_pow_eight_proof n hperf hn

theorem OddPerfectRadical.perfect_radical_pow_eight_sharpness :
    (Nat.Perfect 33550336 ∧
      33550336 ^ 5 < 2 ^ 21 * (∏ p ∈ (33550336 : ℕ).primeFactors, p) ^ 8) ∧
    (Nat.Perfect 8589869056 ∧
      2097200 * (∏ p ∈ (8589869056 : ℕ).primeFactors, p) ^ 8 < 8589869056 ^ 5 ∧
      8589869056 ^ 5 < 2097201 * (∏ p ∈ (8589869056 : ℕ).primeFactors, p) ^ 8) :=
  OddPerfectRadical.Internal.perfect_radical_pow_eight_sharpness_proof
