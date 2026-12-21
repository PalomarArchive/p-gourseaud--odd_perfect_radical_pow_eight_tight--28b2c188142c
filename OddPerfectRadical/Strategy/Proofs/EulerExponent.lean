module

public import OddPerfectRadical.Strategy.EulerExponentTrack
public import OddPerfectRadical.Strategy.Proofs.CanonicalForm

/-!
# Unconditional Euler-Exponent Structure (`s = 1`, `α ≥ 5`)

Proves unconditionally in Lean 4 (zero `sorry`, zero `axiom`):
- `radical_le_of_primeFactors_dvd`;
- `squarefree_one_two_squares`: coprime factorization into two simultaneous squares
  `σ 1 (p ^ (k - 1)) = x ^ 2` and `p ^ k + 1 = 2 * y ^ 2` (`k = (α + 1) / 2` odd);
- `squarefree_one_alpha_mod_16`: unconditional obstruction `p % 8 = 1`, `α % 16 = 1`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-- If every prime factor of `M` divides `B` (with `0 < B`), then `radical M ≤ B`. -/
theorem radical_le_of_primeFactors_dvd {M B : ℕ} (hB : 0 < B)
    (hdvd : ∀ q ∈ M.primeFactors, q ∣ B) : radical M ≤ B := by
  have hsub : M.primeFactors ⊆ B.primeFactors := fun q hq ↦
    Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq, hdvd q hq, hB.ne'⟩
  have hrad_le : radical M ≤ radical B := by
    unfold radical
    exact Finset.prod_le_prod_of_subset_of_one_le hsub fun q hq _ ↦
      (Nat.prime_of_mem_primeFactors hq).one_le
  have hrad_dvd : radical B ∣ B := by
    unfold radical
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hB.ne']
    rw [Finsupp.prod, Nat.support_factorization]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun q hq ↦ ?_
    have hne : B.factorization q ≠ 0 := by
      rw [← Finsupp.mem_support_iff, Nat.support_factorization]
      exact hq
    exact dvd_pow_self q hne
  exact le_trans hrad_le (Nat.le_of_dvd hB hrad_dvd)


private theorem exists_sq_of_coprime_mul_eq_sq {A B v : ℕ}
    (hcop : Nat.Coprime A B) (hposA : 0 < A) (hposB : 0 < B) (hmul : A * B = v ^ 2) :
    ∃ x y : ℕ, A = x ^ 2 ∧ B = y ^ 2 ∧ v = x * y := by
  have hv_pos : 0 < v := by
    by_contra hv0
    have : v = 0 := by omega
    rw [this] at hmul
    have : 0 < A * B := Nat.mul_pos hposA hposB
    omega
  have hA_even : ∀ q : ℕ, Even (A.factorization q) := by
    intro q
    by_cases hqA : A.factorization q = 0
    · rw [hqA]; exact ⟨0, rfl⟩
    · have hq_prime : q.Prime := by
        by_contra hnp
        exact hqA (Nat.factorization_eq_zero_of_not_prime A hnp)
      have hqB : B.factorization q = 0 := by
        have hq_dvd_A : q ∣ A := by
          have : 1 ≤ A.factorization q := Nat.pos_of_ne_zero hqA
          simpa using (hq_prime.pow_dvd_iff_le_factorization hposA.ne').mpr this
        have hq_ndvd_B : ¬ (q ∣ B) := fun hq_dvd_B ↦
          hq_prime.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hq_dvd_A hq_dvd_B)
        exact Nat.factorization_eq_zero_of_not_dvd hq_ndvd_B
      have hsum : A.factorization q + B.factorization q = 2 * v.factorization q := by
        have h1 : (A * B).factorization q = (v ^ 2).factorization q := by rw [hmul]
        rw [Nat.factorization_mul hposA.ne' hposB.ne', Nat.factorization_pow] at h1
        simpa using h1
      rw [hqB, add_zero] at hsum
      exact ⟨v.factorization q, by omega⟩
  have hB_even : ∀ q : ℕ, Even (B.factorization q) := by
    intro q
    by_cases hqB : B.factorization q = 0
    · rw [hqB]; exact ⟨0, rfl⟩
    · have hq_prime : q.Prime := by
        by_contra hnp
        exact hqB (Nat.factorization_eq_zero_of_not_prime B hnp)
      have hqA : A.factorization q = 0 := by
        have hq_dvd_B : q ∣ B := by
          have : 1 ≤ B.factorization q := Nat.pos_of_ne_zero hqB
          simpa using (hq_prime.pow_dvd_iff_le_factorization hposB.ne').mpr this
        have hq_ndvd_A : ¬ (q ∣ A) := fun hq_dvd_A ↦
          hq_prime.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hq_dvd_A hq_dvd_B)
        exact Nat.factorization_eq_zero_of_not_dvd hq_ndvd_A
      have hsum : A.factorization q + B.factorization q = 2 * v.factorization q := by
        have h1 : (A * B).factorization q = (v ^ 2).factorization q := by rw [hmul]
        rw [Nat.factorization_mul hposA.ne' hposB.ne', Nat.factorization_pow] at h1
        simpa using h1
      rw [hqA, zero_add] at hsum
      exact ⟨v.factorization q, by omega⟩
  let x : ℕ := ∏ q ∈ A.primeFactors, q ^ (A.factorization q / 2)
  let y : ℕ := ∏ q ∈ B.primeFactors, q ^ (B.factorization q / 2)
  have hx : A = x ^ 2 := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hposA.ne']
    rw [Finsupp.prod, Nat.support_factorization]
    dsimp only [x]
    rw [← prod_pow]
    refine prod_congr rfl fun q _ ↦ ?_
    rw [← pow_mul]
    congr 1
    rcases hA_even q with ⟨r, hr⟩
    omega
  have hy : B = y ^ 2 := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hposB.ne']
    rw [Finsupp.prod, Nat.support_factorization]
    dsimp only [y]
    rw [← prod_pow]
    refine prod_congr rfl fun q _ ↦ ?_
    rw [← pow_mul]
    congr 1
    rcases hB_even q with ⟨r, hr⟩
    omega
  have hxy : v = x * y := by
    have hsq : v ^ 2 = (x * y) ^ 2 := by
      calc
        v ^ 2 = A * B := hmul.symm
        _ = x ^ 2 * y ^ 2 := by rw [hx, hy]
        _ = (x * y) ^ 2 := by ring
    exact Nat.pow_left_injective (by decide : 2 ≠ 0) hsq
  exact ⟨x, y, hx, hy, hxy⟩

private theorem sigma_one_prime_pow_factor_half {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    σ 1 (p ^ (2 * k - 1)) = σ 1 (p ^ (k - 1)) * (p ^ k + 1) := by
  have h1 : 1 + (p - 1) * σ 1 (p ^ (2 * k - 1)) = p ^ (2 * k) := by
    have hsub : 2 * k - 1 + 1 = 2 * k := by omega
    simpa [hsub] using one_add_pred_mul_sigma_one_prime_pow hp (2 * k - 1)
  have h2 : 1 + (p - 1) * σ 1 (p ^ (k - 1)) = p ^ k := by
    have hsub : k - 1 + 1 = k := by omega
    simpa [hsub] using one_add_pred_mul_sigma_one_prime_pow hp (k - 1)
  have hp_gt1 : 0 < p - 1 := by
    have := hp.two_le
    omega
  have hmul_eq : (p - 1) * σ 1 (p ^ (2 * k - 1)) = (p - 1) * (σ 1 (p ^ (k - 1)) * (p ^ k + 1)) := by
    have hz1 : (1 : ℤ) + ((p - 1 : ℕ) : ℤ) * (σ 1 (p ^ (2 * k - 1)) : ℤ) = (p : ℤ) ^ (2 * k) := by
      exact_mod_cast h1
    have hz2 : (1 : ℤ) + ((p - 1 : ℕ) : ℤ) * (σ 1 (p ^ (k - 1)) : ℤ) = (p : ℤ) ^ k := by
      exact_mod_cast h2
    have hpow2k : (p : ℤ) ^ (2 * k) = ((p : ℤ) ^ k) ^ 2 := by
      rw [← pow_mul, mul_comm]
    have hz : ((p - 1 : ℕ) : ℤ) * (σ 1 (p ^ (2 * k - 1)) : ℤ) =
        ((p - 1 : ℕ) : ℤ) * ((σ 1 (p ^ (k - 1)) : ℤ) * ((p : ℤ) ^ k + 1)) := by
      have hA : ((p - 1 : ℕ) : ℤ) * (σ 1 (p ^ (2 * k - 1)) : ℤ) = (p : ℤ) ^ (2 * k) - 1 := by
        linarith
      have hB : ((p - 1 : ℕ) : ℤ) * (σ 1 (p ^ (k - 1)) : ℤ) = (p : ℤ) ^ k - 1 := by
        linarith
      calc
        ((p - 1 : ℕ) : ℤ) * (σ 1 (p ^ (2 * k - 1)) : ℤ) = ((p : ℤ) ^ k) ^ 2 - 1 := by
          rw [hA, hpow2k]
        _ = ((p : ℤ) ^ k - 1) * ((p : ℤ) ^ k + 1) := by ring
        _ = ((p - 1 : ℕ) : ℤ) * (σ 1 (p ^ (k - 1)) : ℤ) * ((p : ℤ) ^ k + 1) := by rw [← hB]
        _ = ((p - 1 : ℕ) : ℤ) * ((σ 1 (p ^ (k - 1)) : ℤ) * ((p : ℤ) ^ k + 1)) := by ring
    exact_mod_cast hz
  exact Nat.mul_left_cancel hp_gt1 hmul_eq

/-- **[Track 1 — Nagell–Ljunggren regime (`s = 1`)]**:
When `s = 1`, setting `k = (α + 1) / 2` (odd), the two factors `σ 1 (p ^ (k - 1))`
and `(p ^ k + 1) / 2` are coprime and **both are perfect squares**:
`σ 1 (p ^ (k - 1)) = x ^ 2` and `p ^ k + 1 = 2 * y ^ 2` with `v = x * y`. -/
theorem squarefree_one_two_squares (n : ℕ) (P : OddPerfectParams n) (hs1 : P.s = 1) :
    let k := (P.α + 1) / 2
    Odd k ∧ ∃ x y : ℕ, σ 1 (P.p ^ (k - 1)) = x ^ 2 ∧ P.p ^ k + 1 = 2 * y ^ 2 ∧ P.v = x * y := by
  intro k
  have hk_eq : 2 * k = P.α + 1 := by
    have := P.hα4
    omega
  have hk_odd : Odd k := Nat.odd_iff.mpr (by have := P.hα4; omega)
  have hk_pos : 1 ≤ k := by omega
  refine ⟨hk_odd, ?_⟩
  have hα_eq : P.α = 2 * k - 1 := by omega
  have hfac : σ 1 (P.p ^ P.α) = σ 1 (P.p ^ (k - 1)) * (P.p ^ k + 1) := by
    rw [hα_eq]
    exact sigma_one_prime_pow_factor_half P.hp_prime hk_pos
  have hp_odd : Odd P.p := Nat.odd_iff.mpr (by have := P.hp4; omega)
  have hpk_even : Even (P.p ^ k + 1) := by
    have : Odd (P.p ^ k) := hp_odd.pow
    exact this.add_one
  obtain ⟨B, hB_eq⟩ := even_iff_two_dvd.mp hpk_even
  set A : ℕ := σ 1 (P.p ^ (k - 1))
  have hAB_eq : A * B = P.v ^ 2 := by
    have h2 : 2 * (A * B) = 2 * P.v ^ 2 := by
      calc
        2 * (A * B) = A * (2 * B) := by ring
        _ = A * (P.p ^ k + 1) := by rw [← hB_eq]
        _ = σ 1 (P.p ^ P.α) := hfac.symm
        _ = 2 * P.s * P.v ^ 2 := P.hsigma_p
        _ = 2 * P.v ^ 2 := by rw [hs1, mul_one]
    omega
  have hA_odd : Odd A := by
    have hkm1_even : ¬ Odd (k - 1) := by
      rw [Nat.odd_iff]
      have := Nat.odd_iff.mp hk_odd
      omega
    have hnot_ev : ¬ Even A := by
      rw [even_sigma_one_prime_pow_iff P.hp_prime hp_odd (k - 1)]
      exact hkm1_even
    exact Nat.not_even_iff_odd.mp hnot_ev
  have hcop : Nat.Coprime A B := by
    refine Nat.coprime_of_dvd fun q hq hqA hqB ↦ ?_
    have hq_pk1 : q ∣ P.p ^ k + 1 := by
      rw [hB_eq]
      exact dvd_mul_of_dvd_right hqB 2
    have h1 : 1 + (P.p - 1) * A = P.p ^ k := by
      have hsub : k - 1 + 1 = k := by omega
      simpa [A, hsub] using one_add_pred_mul_sigma_one_prime_pow P.hp_prime (k - 1)
    have hq_lhs : q ∣ (P.p - 1) * A := dvd_mul_of_dvd_right hqA (P.p - 1)
    have hq_2 : q ∣ 2 := by
      have hsum : (P.p - 1) * A + 2 = P.p ^ k + 1 := by omega
      rw [← hsum] at hq_pk1
      exact (Nat.dvd_add_right hq_lhs).mp hq_pk1
    have hq_eq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq_2
    rw [hq_eq2] at hqA
    exact (Nat.not_even_iff_odd.mpr hA_odd) (even_iff_two_dvd.mpr hqA)
  have hA_pos : 0 < A := by
    dsimp only [A]
    rw [sigma_one_prime_pow P.hp_prime]
    exact Finset.sum_pos (fun i _ ↦ pow_pos P.hp_prime.pos i) ⟨0, by simp⟩
  have hB_pos : 0 < B := by
    have : 0 < P.p ^ k + 1 := Nat.succ_pos _
    omega
  obtain ⟨x, y, hx, hy, hxy⟩ := exists_sq_of_coprime_mul_eq_sq hcop hA_pos hB_pos hAB_eq
  refine ⟨x, y, hx, ?_, hxy⟩
  rw [hB_eq, hy]

private theorem sigma_one_prime_pow_mod_eight_of_mod_eight_eq_one
    {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 1) (e : ℕ) :
    σ 1 (p ^ e) % 8 = (e + 1) % 8 := by
  rw [sigma_one_prime_pow hp]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hp8, one_pow]
    omega

/-- **[Track 1 — Unconditional obstruction mod 8 / mod 16 when `s = 1`]**:
If `s = 1`, then `p ≡ 1 [MOD 8]` and `α ≡ 1 [MOD 16]`.
In particular, if `5 ≤ α`, then necessarily `17 ≤ α` (unconditionally ruling out
`α = 5, 9, 13`). -/
theorem squarefree_one_alpha_mod_16 (n : ℕ) (P : OddPerfectParams n) (hs1 : P.s = 1) :
    P.p % 8 = 1 ∧ P.α % 16 = 1 ∧ (5 ≤ P.α → 17 ≤ P.α) := by
  obtain ⟨hk_odd, x, y, hx, hy, _⟩ := squarefree_one_two_squares n P hs1
  set k : ℕ := (P.α + 1) / 2
  have hk_eq : 2 * k = P.α + 1 := by
    have := P.hα4
    omega
  have hy_odd : Odd y := by
    have hpk4 : P.p ^ k % 4 = 1 := by
      rw [Nat.pow_mod, P.hp4, one_pow]
      rfl
    have h2y2_4 : (2 * y ^ 2) % 4 = 2 := by
      rw [← hy]
      omega
    rcases Nat.even_or_odd y with hyev | hyod
    · exfalso
      rcases hyev with ⟨r, rfl⟩
      have : (2 * (r + r) ^ 2) % 4 = 0 := by
        have : 2 * (r + r) ^ 2 = 4 * (2 * r ^ 2) := by ring
        rw [this]
        exact Nat.mul_mod_right 4 _
      omega
    · exact hyod
  have hy2_8 : y ^ 2 % 8 = 1 := by
    have hym2 : y % 2 = 1 := Nat.odd_iff.mp hy_odd
    rw [sq, Nat.mul_mod]
    have hcases : y % 8 = 1 ∨ y % 8 = 3 ∨ y % 8 = 5 ∨ y % 8 = 7 := by omega
    rcases hcases with h | h | h | h <;> simp [h]
  have hpk8 : P.p ^ k % 8 = 1 := by
    have h2y2_8 : (2 * y ^ 2) % 8 = 2 := by
      rw [Nat.mul_mod, hy2_8]
    omega
  have hp8 : P.p % 8 = 1 := by
    have hcases : P.p % 8 = 1 ∨ P.p % 8 = 5 := by
      have := P.hp4
      omega
    rcases hcases with h1 | h5
    · exact h1
    · exfalso
      rcases hk_odd with ⟨j, hj⟩
      have h5pow : ∀ m : ℕ, 5 ^ (2 * m + 1) % 8 = 5 := by
        intro m
        induction m with
        | zero => decide
        | succ m ih =>
          have hsplit : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
          rw [hsplit, pow_add, Nat.mul_mod, ih]
          decide
      have : P.p ^ k % 8 = 5 := by
        rw [Nat.pow_mod, h5, hj]
        exact h5pow j
      omega
  have hx2_8_eq : x ^ 2 % 8 = k % 8 := by
    have hmod := sigma_one_prime_pow_mod_eight_of_mod_eight_eq_one P.hp_prime hp8 (k - 1)
    have hsub : k - 1 + 1 = k := by omega
    rw [hx, hsub] at hmod
    exact hmod
  have hx_odd : Odd x := by
    have hk2 : k % 2 = 1 := Nat.odd_iff.mp hk_odd
    have hx2_2 : x ^ 2 % 2 = 1 := by omega
    rcases Nat.even_or_odd x with hxev | hxod
    · exfalso
      rcases hxev with ⟨r, rfl⟩
      have : (r + r) ^ 2 % 2 = 0 := by
        have : (r + r) ^ 2 = 2 * (2 * r ^ 2) := by ring
        rw [this]
        exact Nat.mul_mod_right 2 _
      omega
    · exact hxod
  have hx2_8 : x ^ 2 % 8 = 1 := by
    have hxm2 : x % 2 = 1 := Nat.odd_iff.mp hx_odd
    rw [sq, Nat.mul_mod]
    have hcases : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
    rcases hcases with h | h | h | h <;> simp [h]
  have hk8 : k % 8 = 1 := by omega
  have hα16 : P.α % 16 = 1 := by omega
  refine ⟨hp8, hα16, fun hα5 ↦ by omega⟩


end Strategy.Proofs
