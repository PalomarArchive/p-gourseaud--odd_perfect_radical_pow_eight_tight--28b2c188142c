module

public import OddPerfectRadical.Strategy.Proofs.GrunAndMinFac
public import OddPerfectRadical.Strategy.Proofs.NagellLjunggren
import Mathlib.Tactic.NormNum.Prime

/-!
# Unconditional Cyclotomic Structure in the Regime `α ≥ 5`

Proves unconditionally in Lean 4 (100% over `ℕ` / `ℤ`, zero `ℝ`, zero `sorry`, zero `axiom`)
the arithmetic and cyclotomic two-half factorization of `P.s` when `5 ≤ P.α`:
1. `alpha_ge_five_s_arith_structure`;
2. `s_primeFactors_cyclotomic_dichotomy`;
3. `alpha_ge_five_s_half_factorization`;
4. `alpha_ge_five_exists_odd_cyclotomic_factor_of_s`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Polynomial
open scoped sigma

/-! ### Block 0 — Private helpers (`_ag5`, 100% `ℕ`/`ℤ`) -/

private theorem m_pos_ag5 {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_ag5 {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem hp5_ag5 {n : ℕ} (P : OddPerfectParams n) : 5 ≤ P.p := by
  have h2 := P.hp_prime.two_le
  have h4 := P.hp4
  omega

private theorem odd_of_dvd_odd_ag5 {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem factorization_le_one_of_squarefree_ag5 {s q : ℕ} (hs : Squarefree s)
    (hq : q.Prime) : s.factorization q ≤ 1 := by
  by_contra h
  have h2 : 2 ≤ s.factorization q := by omega
  have hq2 : q ^ 2 ∣ s := (hq.pow_dvd_iff_le_factorization hs.ne_zero).mpr h2
  rw [sq] at hq2
  exact hq.not_isUnit (hs q hq2)

private theorem factorization_eq_one_of_mem_primeFactors_squarefree_ag5 {s q : ℕ}
    (hs : Squarefree s) (hq : q ∈ s.primeFactors) : s.factorization q = 1 := by
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hle1 : s.factorization q ≤ 1 := factorization_le_one_of_squarefree_ag5 hs hq_prime
  have hne0 : s.factorization q ≠ 0 := by
    rw [← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hq
  omega

private theorem prime_dvd_finset_prod_int_ag5 {ι : Type*} (S : Finset ι) (f : ι → ℤ)
    {q : ℕ} (hq : q.Prime) (hdvd : (q : ℤ) ∣ ∏ i ∈ S, f i) :
    ∃ i ∈ S, (q : ℤ) ∣ f i := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact absurd (Int.natCast_dvd_natCast.mp hdvd) hq.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    have hnat : q ∣ (f a * ∏ i ∈ s, f i).natAbs := Int.natCast_dvd.mp hdvd
    rw [Int.natAbs_mul] at hnat
    rcases hq.dvd_mul.mp hnat with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, Int.natCast_dvd.mpr h1⟩
    · obtain ⟨i, hi, hqi⟩ := ih (Int.natCast_dvd.mpr h2)
      exact ⟨i, Finset.mem_insert_of_mem hi, hqi⟩

private theorem sigma_one_prime_pow_factor_half_ag5 {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    σ 1 (p ^ (2 * k - 1)) = σ 1 (p ^ (k - 1)) * (p ^ k + 1) := by
  have h1 : 1 + (p - 1) * σ 1 (p ^ (2 * k - 1)) = p ^ (2 * k) := by
    have hsub : 2 * k - 1 + 1 = 2 * k := by omega
    have h := one_add_pred_mul_sigma_one_prime_pow hp (2 * k - 1)
    rwa [hsub] at h
  have h2 : 1 + (p - 1) * σ 1 (p ^ (k - 1)) = p ^ k := by
    have hsub : k - 1 + 1 = k := by omega
    have h := one_add_pred_mul_sigma_one_prime_pow hp (k - 1)
    rwa [hsub] at h
  have hpow : p ^ (2 * k) = p ^ k * p ^ k := by
    rw [two_mul, pow_add]
  have hsum : 1 + (p - 1) * (σ 1 (p ^ (k - 1)) * (p ^ k + 1)) + p ^ k = p ^ (2 * k) + p ^ k := by
    calc
      1 + (p - 1) * (σ 1 (p ^ (k - 1)) * (p ^ k + 1)) + p ^ k
        = (1 + (p - 1) * σ 1 (p ^ (k - 1))) * (p ^ k + 1) := by ring
      _ = p ^ k * (p ^ k + 1) := by rw [h2]
      _ = p ^ k * p ^ k + p ^ k := by ring
      _ = p ^ (2 * k) + p ^ k := by rw [← hpow]
  have hprod : 1 + (p - 1) * (σ 1 (p ^ (k - 1)) * (p ^ k + 1)) = p ^ (2 * k) :=
    Nat.add_right_cancel hsum
  have hmul : (p - 1) * σ 1 (p ^ (2 * k - 1)) =
      (p - 1) * (σ 1 (p ^ (k - 1)) * (p ^ k + 1)) :=
    Nat.add_left_cancel (h1.trans hprod.symm)
  exact Nat.mul_left_cancel (by have := hp.two_le; omega) hmul

private theorem add_one_dvd_pow_add_one_of_odd_ag5 {p k : ℕ} (hk : Odd k) :
    p + 1 ∣ p ^ k + 1 := by
  by_cases hp0 : p = 0
  · subst hp0
    exact one_dvd _
  · have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hp0
    have hsq : (p + 1) * (p - 1) + 1 = p ^ 2 := by
      have h1 : (p + 1) * (p - 1) + (p + 1) = p ^ 2 + p := by
        calc
          (p + 1) * (p - 1) + (p + 1) = (p + 1) * (p - 1 + 1) := by ring
          _ = (p + 1) * p := by rw [Nat.sub_add_cancel hp1]
          _ = p ^ 2 + p := by ring
      omega
    rcases hk with ⟨t, rfl⟩
    induction t with
    | zero =>
      rw [mul_zero, zero_add, pow_one]
    | succ t ih =>
      have hexp : 2 * (t + 1) + 1 = 2 + (2 * t + 1) := by omega
      have hdecomp :
          p ^ (2 * (t + 1) + 1) + 1 =
            (p + 1) * ((p - 1) * p ^ (2 * t + 1)) + (p ^ (2 * t + 1) + 1) := by
        calc
          p ^ (2 * (t + 1) + 1) + 1 = p ^ 2 * p ^ (2 * t + 1) + 1 := by rw [hexp, pow_add]
          _ = ((p + 1) * (p - 1) + 1) * p ^ (2 * t + 1) + 1 := by rw [← hsq]
          _ = (p + 1) * ((p - 1) * p ^ (2 * t + 1)) + (p ^ (2 * t + 1) + 1) := by ring
      rw [hdecomp]
      exact dvd_add (dvd_mul_right _ _) ih

private theorem radical_eq_self_of_squarefree_ag5 {s : ℕ} (hs : Squarefree s) :
    radical s = s := by
  unfold radical
  exact Nat.prod_primeFactors_of_squarefree hs

private theorem eq_of_squarefree_mul_sq_eq_ag5 {s₁ s₂ w₁ w₂ : ℕ}
    (hs₁ : Squarefree s₁) (hs₂ : Squarefree s₂) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (heq : s₁ * w₁ ^ 2 = s₂ * w₂ ^ 2) : s₁ = s₂ := by
  have hs₁_ne : s₁ ≠ 0 := hs₁.ne_zero
  have hs₂_ne : s₂ ≠ 0 := hs₂.ne_zero
  have hfact : s₁.factorization = s₂.factorization := by
    ext q
    by_cases hq : q.Prime
    · have h1 : s₁.factorization q ≤ 1 := factorization_le_one_of_squarefree_ag5 hs₁ hq
      have h2 : s₂.factorization q ≤ 1 := factorization_le_one_of_squarefree_ag5 hs₂ hq
      have hL : (s₁ * w₁ ^ 2).factorization q = s₁.factorization q + 2 * w₁.factorization q := by
        rw [Nat.factorization_mul hs₁_ne (pow_ne_zero 2 hw₁.ne'), add_apply,
          Nat.factorization_pow, smul_apply, smul_eq_mul]
      have hR : (s₂ * w₂ ^ 2).factorization q = s₂.factorization q + 2 * w₂.factorization q := by
        rw [Nat.factorization_mul hs₂_ne (pow_ne_zero 2 hw₂.ne'), add_apply,
          Nat.factorization_pow, smul_apply, smul_eq_mul]
      have heq_q : (s₁ * w₁ ^ 2).factorization q = (s₂ * w₂ ^ 2).factorization q := by rw [heq]
      omega
    · rw [Nat.factorization_eq_zero_of_not_prime s₁ hq,
        Nat.factorization_eq_zero_of_not_prime s₂ hq]
  rw [← Nat.prod_factorization_pow_eq_self hs₁_ne, ← Nat.prod_factorization_pow_eq_self hs₂_ne,
    hfact]

private theorem coprime_sq_mul_squarefree_factor_ag5 {A B s v : ℕ}
    (hcop : Nat.Coprime A B) (hA : 0 < A) (hB : 0 < B)
    (hs : Squarefree s) (hs_pos : 0 < s) (hv_pos : 0 < v)
    (hAB : A * B = s * v ^ 2) :
    ∃ sA sB x y : ℕ,
      0 < sA ∧ 0 < sB ∧ 0 < x ∧ 0 < y ∧
      Squarefree sA ∧ Squarefree sB ∧
      Nat.Coprime sA sB ∧ Nat.Coprime x y ∧
      A = sA * x ^ 2 ∧ B = sB * y ^ 2 ∧
      s = sA * sB ∧ v = x * y := by
  obtain ⟨sA, x, hsA_pos, hx_pos, hx2sA_eq, hsA_sf⟩ := Nat.sq_mul_squarefree_of_pos hA
  obtain ⟨sB, y, hsB_pos, hy_pos, hy2sB_eq, hsB_sf⟩ := Nat.sq_mul_squarefree_of_pos hB
  have hA_eq : A = sA * x ^ 2 := by rw [← hx2sA_eq, mul_comm]
  have hB_eq : B = sB * y ^ 2 := by rw [← hy2sB_eq, mul_comm]
  have hsA_dvd_A : sA ∣ A := ⟨x ^ 2, hA_eq⟩
  have hsB_dvd_B : sB ∣ B := ⟨y ^ 2, hB_eq⟩
  have hx_dvd_A : x ∣ A := ⟨sA * x, by rw [hA_eq]; ring⟩
  have hy_dvd_B : y ∣ B := ⟨sB * y, by rw [hB_eq]; ring⟩
  have hcop_s : Nat.Coprime sA sB := (hcop.coprime_dvd_left hsA_dvd_A).coprime_dvd_right hsB_dvd_B
  have hcop_xy : Nat.Coprime x y := (hcop.coprime_dvd_left hx_dvd_A).coprime_dvd_right hy_dvd_B
  have hsAB_sf : Squarefree (sA * sB) := (Nat.squarefree_mul hcop_s).mpr ⟨hsA_sf, hsB_sf⟩
  have hprod_eq : (sA * sB) * (x * y) ^ 2 = s * v ^ 2 := by
    calc
      (sA * sB) * (x * y) ^ 2 = (sA * x ^ 2) * (sB * y ^ 2) := by ring
      _ = A * B := by rw [← hA_eq, ← hB_eq]
      _ = s * v ^ 2 := hAB
  have hs_eq : s = sA * sB :=
    (eq_of_squarefree_mul_sq_eq_ag5 hsAB_sf hs (Nat.mul_pos hx_pos hy_pos) hv_pos hprod_eq).symm
  have hv_sq : (x * y) ^ 2 = v ^ 2 := by
    rw [← hs_eq] at hprod_eq
    exact Nat.mul_left_cancel hs_pos hprod_eq
  have hv_eq : v = x * y := (Nat.pow_left_injective (by decide : 2 ≠ 0) hv_sq).symm
  exact ⟨sA, sB, x, y, hsA_pos, hsB_pos, hx_pos, hy_pos, hsA_sf, hsB_sf, hcop_s, hcop_xy,
    hA_eq, hB_eq, hs_eq, hv_eq⟩

private theorem five_pow_odd_mod_eight_ag5 (t : ℕ) : 5 ^ (2 * t + 1) % 8 = 5 := by
  induction t with
  | zero => decide
  | succ t ih =>
    have hexp : 2 * (t + 1) + 1 = (2 * t + 1) + 2 := by omega
    rw [hexp, pow_add, Nat.mul_mod, ih]
    decide

/-! ### Block 1 — Unconditional arithmetic and cyclotomic structure (`ℕ`/`ℤ`) -/

/-- **[Block 1 — Theorem 1]** Complete arithmetic structure of the squarefree part `P.s`
when `5 ≤ P.α`: non-triviality `3 ≤ P.s` (via Nagell–Ljunggren), divisibilities in `P.m`,
`P.index`, and their radicals, `7 * P.s ≤ P.m` (via Brauer), upper bounds `8 * P.s * P.v ^ 2 < 5 * P.p ^ P.α`,
`n < P.index * (P.p ^ P.α) ^ 2`, and odd parity of the valuations of every `q ∈ P.s.primeFactors`
in `σ 1 (P.p ^ P.α)` and `P.index`. -/
theorem alpha_ge_five_s_arith_structure
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) :
    P.s ≠ 1 ∧ Odd P.s ∧ Squarefree P.s ∧ 3 ≤ P.s ∧ 1 ≤ omega P.s ∧
    Nat.Coprime P.p P.s ∧ P.p ∉ P.s.primeFactors ∧
    P.s ∣ P.m ∧ P.s ∣ P.index ∧ P.s ∣ radical P.m ∧ P.s ∣ radical P.index ∧
    7 * P.s ≤ P.m ∧
    8 * P.s * P.v ^ 2 < 5 * P.p ^ P.α ∧ P.s * P.v ^ 2 < P.p ^ P.α ∧ P.s < P.p ^ P.α ∧
    n < P.index * (P.p ^ P.α) ^ 2 ∧
    ∀ q ∈ P.s.primeFactors,
      q.Prime ∧ Odd q ∧ 3 ≤ q ∧ q ≠ P.p ∧ q ∈ P.m.primeFactors ∧ q ∈ P.index.primeFactors ∧
      Odd ((σ 1 (P.p ^ P.α)).factorization q) ∧ Odd (P.index.factorization q) := by
  have hm_pos : 0 < P.m := m_pos_ag5 P
  have hd_pos : 0 < P.index := index_pos_ag5 P
  have hs_ne1 : P.s ≠ 1 := fun hs1 ↦ no_odd_perfect_alpha_ge_five_squarefree_one n P hα5 hs1
  have hs_dvd_m : P.s ∣ P.m := ⟨P.u * P.v, by dsimp only [OddPerfectParams.m]; ring⟩
  have hs_dvd_d : P.s ∣ P.index := ⟨P.u ^ 2, rfl⟩
  have hs_dvd_n : P.s ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow hs_dvd_m (by decide)) _
  have hs_odd : Odd P.s := odd_of_dvd_odd_ag5 hodd hs_dvd_n
  have hs_ge3 : 3 ≤ P.s := by
    have := P.hs_pos
    have := Nat.odd_iff.mp hs_odd
    omega
  have hs_ω1 : 1 ≤ omega P.s := by
    unfold omega
    have hne : P.s.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
    exact Finset.card_pos.mpr hne
  have hcop_ps : Nat.Coprime P.p P.s := P.hcop.coprime_dvd_right hs_dvd_m
  have hp_not_mem_s : P.p ∉ P.s.primeFactors := fun hmem ↦
    P.hp_prime.not_dvd_one
      (by rw [← hcop_ps.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mem_primeFactors hmem))
  have hs_rad_eq : radical P.s = P.s := radical_eq_self_of_squarefree_ag5 P.hs_squarefree
  have hs_pf_sub_m : P.s.primeFactors ⊆ P.m.primeFactors := fun q hq ↦
    Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hq,
        dvd_trans (Nat.dvd_of_mem_primeFactors hq) hs_dvd_m, hm_pos.ne'⟩
  have hs_pf_sub_d : P.s.primeFactors ⊆ P.index.primeFactors := fun q hq ↦
    Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hq,
        dvd_trans (Nat.dvd_of_mem_primeFactors hq) hs_dvd_d, hd_pos.ne'⟩
  have hs_dvd_rad_m : P.s ∣ radical P.m := by
    rw [← hs_rad_eq]
    unfold radical
    exact Finset.prod_dvd_prod_of_subset _ _ _ hs_pf_sub_m
  have hs_dvd_rad_d : P.s ∣ radical P.index := by
    rw [← hs_rad_eq]
    unfold radical
    exact Finset.prod_dvd_prod_of_subset _ _ _ hs_pf_sub_d
  have h7s_le_m : 7 * P.s ≤ P.m := by
    have hrad_m_pos : 0 < radical P.m := (radical_dvd_self hm_pos.ne').2
    have hs_le_rad : P.s ≤ radical P.m := Nat.le_of_dvd hrad_m_pos hs_dvd_rad_m
    exact le_trans (Nat.mul_le_mul_left 7 hs_le_rad) (seven_mul_radical_m_le n hodd hperf P).1
  have h8sv2_lt : 8 * P.s * P.v ^ 2 < 5 * P.p ^ P.α := by
    have hIp := (dris_abundancy_inequality n P).1
    rw [P.hsigma_p] at hIp
    calc
      8 * P.s * P.v ^ 2 = 4 * (2 * P.s * P.v ^ 2) := by ring
      _ < 5 * P.p ^ P.α := hIp
  have hsv2_lt : P.s * P.v ^ 2 < P.p ^ P.α := by
    have h8' : 8 * (P.s * P.v ^ 2) < 5 * P.p ^ P.α := by
      rw [← mul_assoc]
      exact h8sv2_lt
    omega
  have hs_lt : P.s < P.p ^ P.α := by
    have hv2_ge1 : 1 ≤ P.v ^ 2 := pow_pos P.hv_pos 2
    have hle : P.s ≤ P.s * P.v ^ 2 := Nat.le_mul_of_pos_right P.s hv2_ge1
    exact lt_of_le_of_lt hle hsv2_lt
  have hn_lt : n < P.index * (P.p ^ P.α) ^ 2 := by
    have hn_factor : n = (P.index * P.p ^ P.α) * (P.s * P.v ^ 2) := by
      conv_lhs => rw [P.hn_eq]
      dsimp only [OddPerfectParams.index]
      ring
    have hdp_pos : 0 < P.index * P.p ^ P.α := Nat.mul_pos hd_pos (pow_pos P.hp_prime.pos P.α)
    calc
      n = (P.index * P.p ^ P.α) * (P.s * P.v ^ 2) := hn_factor
      _ < (P.index * P.p ^ P.α) * P.p ^ P.α := Nat.mul_lt_mul_of_pos_left hsv2_lt hdp_pos
      _ = P.index * (P.p ^ P.α) ^ 2 := by ring
  have hq_spec : ∀ q ∈ P.s.primeFactors,
      q.Prime ∧ Odd q ∧ 3 ≤ q ∧ q ≠ P.p ∧ q ∈ P.m.primeFactors ∧ q ∈ P.index.primeFactors ∧
      Odd ((σ 1 (P.p ^ P.α)).factorization q) ∧ Odd (P.index.factorization q) := by
    intro q hq
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd_s : q ∣ P.s := Nat.dvd_of_mem_primeFactors hq
    have hq_odd : Odd q := odd_of_dvd_odd_ag5 hs_odd hq_dvd_s
    have hq3 : 3 ≤ q := by
      have := hq_prime.two_le
      have := Nat.odd_iff.mp hq_odd
      omega
    have hq_ne_p : q ≠ P.p := fun heq ↦ hp_not_mem_s (heq ▸ hq)
    have hq_mem_m : q ∈ P.m.primeFactors := hs_pf_sub_m hq
    have hq_mem_d : q ∈ P.index.primeFactors := hs_pf_sub_d hq
    have hs_fact_q : P.s.factorization q = 1 :=
      factorization_eq_one_of_mem_primeFactors_squarefree_ag5 P.hs_squarefree hq
    have h2_fact_q : (2 : ℕ).factorization q = 0 := by
      refine Nat.factorization_eq_zero_of_not_dvd fun hq2 ↦ ?_
      have hle := Nat.le_of_dvd (by decide : 0 < 2) hq2
      omega
    have hσ_fact_q : (σ 1 (P.p ^ P.α)).factorization q = 2 * P.v.factorization q + 1 := by
      rw [P.hsigma_p, Nat.factorization_mul (mul_ne_zero (by decide) P.hs_pos.ne')
          (pow_ne_zero 2 P.hv_pos.ne'), add_apply,
        Nat.factorization_mul (by decide) P.hs_pos.ne', add_apply,
        Nat.factorization_pow, smul_apply, smul_eq_mul, h2_fact_q, hs_fact_q, zero_add]
      omega
    have hd_fact_q : P.index.factorization q = 2 * P.u.factorization q + 1 := by
      dsimp only [OddPerfectParams.index]
      rw [Nat.factorization_mul P.hs_pos.ne' (pow_ne_zero 2 P.hu_pos.ne'), add_apply,
        Nat.factorization_pow, smul_apply, smul_eq_mul, hs_fact_q]
      omega
    exact ⟨hq_prime, hq_odd, hq3, hq_ne_p, hq_mem_m, hq_mem_d,
      ⟨P.v.factorization q, hσ_fact_q⟩, ⟨P.u.factorization q, hd_fact_q⟩⟩
  exact ⟨hs_ne1, hs_odd, P.hs_squarefree, hs_ge3, hs_ω1, hcop_ps, hp_not_mem_s,
    hs_dvd_m, hs_dvd_d, hs_dvd_rad_m, hs_dvd_rad_d, h7s_le_m,
    h8sv2_lt, hsv2_lt, hs_lt, hn_lt, hq_spec⟩

/-- **[Block 1 — Theorem 2]** General cyclotomic dichotomy (valid for all `P.α`) on the
prime factors `q ∈ P.s.primeFactors`: either `q ∣ P.p + 1` (branch `c = 2`), or `q` divides
`Φ_c(P.p)` for a divisor `c ∣ P.α + 1` with `3 ≤ c`, in which case `q` is either primitive
(`q % c = 1`) or the unique largest intrinsic prime of `c`, squarefree in `Φ_c(P.p)`. -/
theorem s_primeFactors_cyclotomic_dichotomy
    (n : ℕ) (P : OddPerfectParams n) (q : ℕ) (hq : q ∈ P.s.primeFactors) :
    q ∣ P.p + 1 ∨
    ∃ c ∈ (P.α + 1).divisors, 3 ≤ c ∧
      (q : ℤ) ∣ (Polynomial.cyclotomic c ℤ).eval (P.p : ℤ) ∧
      (q % c = 1 ∨
        (q ∣ c ∧ (∀ r ∈ c.primeFactors, r ≤ q) ∧
          ¬ ((q : ℤ) ^ 2 ∣ (Polynomial.cyclotomic c ℤ).eval (P.p : ℤ)))) := by
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq_dvd_σ : q ∣ σ 1 (P.p ^ P.α) :=
    dvd_trans (Nat.dvd_of_mem_primeFactors hq) ⟨2 * P.v ^ 2, by rw [P.hsigma_p]; ring⟩
  have hq_dvd_prod :
      (q : ℤ) ∣ ∏ c ∈ (P.α + 1).divisors.erase 1, (Polynomial.cyclotomic c ℤ).eval (P.p : ℤ) := by
    rw [← cyclotomic_sigma_factorization P.p P.α P.hp_prime]
    exact Int.natCast_dvd_natCast.mpr hq_dvd_σ
  obtain ⟨c, hc_mem, hq_dvd_phi⟩ :=
    prime_dvd_finset_prod_int_ag5 ((P.α + 1).divisors.erase 1)
      (fun c ↦ (Polynomial.cyclotomic c ℤ).eval (P.p : ℤ)) hq_prime hq_dvd_prod
  rcases Finset.mem_erase.mp hc_mem with ⟨hc_ne1, hc_div⟩
  have hc_pos : 0 < c := Nat.pos_of_mem_divisors hc_div
  have hc_cases : c = 2 ∨ 3 ≤ c := by omega
  rcases hc_cases with rfl | hc3
  · left
    have hphi2 : (Polynomial.cyclotomic 2 ℤ).eval (P.p : ℤ) = ((P.p + 1 : ℕ) : ℤ) := by
      rw [Polynomial.cyclotomic_two, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
        Nat.cast_add, Nat.cast_one]
    rw [hphi2] at hq_dvd_phi
    exact Int.natCast_dvd_natCast.mp hq_dvd_phi
  · right
    have hp_odd : Odd P.p := Nat.odd_iff.mpr (by have := P.hp4; omega)
    exact ⟨c, hc_div, hc3, hq_dvd_phi,
      cyclotomic_prime_dvd_intrinsic_or_mod_eq_one P.hp_prime hp_odd hc3 hq_prime hq_dvd_phi⟩

/-- **[Block 1 — Theorem 3]** Coprime two-half factorization of `P.s` and `P.v` when
`5 ≤ P.α`: setting `k = (P.α + 1) / 2` (odd, `≥ 3`), `σ 1 (P.p ^ (k - 1)) = sA * x ^ 2`
and `P.p ^ k + 1 = 2 * sB * y ^ 2` with `P.s = sA * sB`, `P.v = x * y`, `3 ≤ sA` (by the
Nagell–Ljunggren theorem `no_sq_sigma_prime_pow_even_of_prime_ge_five`), `Nat.Coprime sA (P.p + 1)`,
`¬ (P.s ∣ P.p + 1)`, odd cyclotomic dichotomy on every `q ∈ sA.primeFactors`, and the
obstruction `P.p % 8 = 5 → 3 ≤ sB ∧ sB % 4 = 3 ∧ 2 ≤ omega P.s ∧ 15 ≤ P.s`. -/
theorem alpha_ge_five_s_half_factorization
    (n : ℕ) (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) :
    let k := (P.α + 1) / 2
    Odd k ∧ 3 ≤ k ∧ 2 * k = P.α + 1 ∧
    ∃ sA sB x y : ℕ,
      0 < sA ∧ 0 < sB ∧ 0 < x ∧ 0 < y ∧
      Squarefree sA ∧ Squarefree sB ∧ Odd sA ∧ Odd sB ∧
      Nat.Coprime sA sB ∧ Nat.Coprime x y ∧
      P.s = sA * sB ∧ P.v = x * y ∧
      σ 1 (P.p ^ (k - 1)) = sA * x ^ 2 ∧
      P.p ^ k + 1 = 2 * sB * y ^ 2 ∧
      3 ≤ sA ∧ 1 ≤ omega sA ∧ Nat.Coprime sA (P.p + 1) ∧ ¬ (P.s ∣ P.p + 1) ∧
      (∀ q ∈ sA.primeFactors,
        q ∈ P.s.primeFactors ∧ ¬ (q ∣ P.p + 1) ∧
        ∃ c : ℕ, c ∣ k ∧ Odd c ∧ 3 ≤ c ∧
          (q : ℤ) ∣ (Polynomial.cyclotomic c ℤ).eval (P.p : ℤ) ∧
          (q % c = 1 ∨
            (q ∣ c ∧ (∀ r ∈ c.primeFactors, r ≤ q) ∧
              ¬ ((q : ℤ) ^ 2 ∣ (Polynomial.cyclotomic c ℤ).eval (P.p : ℤ))))) ∧
      (P.p % 8 = 5 → 3 ≤ sB ∧ sB % 4 = 3 ∧ 2 ≤ omega P.s ∧ 15 ≤ P.s) := by
  intro k
  have hk_eq : 2 * k = P.α + 1 := by
    have := P.hα4
    omega
  have hk_odd : Odd k := Nat.odd_iff.mpr (by have := P.hα4; omega)
  have hk3 : 3 ≤ k := by omega
  have hp_odd : Odd P.p := Nat.odd_iff.mpr (by have := P.hp4; omega)
  have hpk_mod4 : P.p ^ k % 4 = 1 := by
    rw [Nat.pow_mod, P.hp4, one_pow]
    decide
  set A : ℕ := σ 1 (P.p ^ (k - 1))
  set B : ℕ := (P.p ^ k + 1) / 2
  have h2B : 2 * B = P.p ^ k + 1 := by omega
  have hB_odd : Odd B := Nat.odd_iff.mpr (by omega)
  have hA_odd : Odd A := by
    have hkm1_not_odd : ¬ Odd (k - 1) := by
      rw [Nat.odd_iff]
      have := Nat.odd_iff.mp hk_odd
      omega
    have hA_not_even : ¬ Even A := by
      dsimp only [A]
      rw [even_sigma_one_prime_pow_iff P.hp_prime hp_odd (k - 1)]
      exact hkm1_not_odd
    exact Nat.not_even_iff_odd.mp hA_not_even
  have hfac : σ 1 (P.p ^ P.α) = A * (P.p ^ k + 1) := by
    have hα_eq : P.α = 2 * k - 1 := by omega
    rw [hα_eq]
    exact sigma_one_prime_pow_factor_half_ag5 P.hp_prime (by omega)
  have hAB_eq : A * B = P.s * P.v ^ 2 := by
    have h2 : 2 * (A * B) = 2 * (P.s * P.v ^ 2) := by
      calc
        2 * (A * B) = A * (2 * B) := by ring
        _ = A * (P.p ^ k + 1) := by rw [h2B]
        _ = σ 1 (P.p ^ P.α) := hfac.symm
        _ = 2 * P.s * P.v ^ 2 := P.hsigma_p
        _ = 2 * (P.s * P.v ^ 2) := by ring
    omega
  have hAB_pos : 0 < A * B := by
    rw [hAB_eq]
    exact Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have hA_pos : 0 < A := Nat.pos_of_ne_zero fun hA0 ↦ by rw [hA0, zero_mul] at hAB_pos; omega
  have hB_pos : 0 < B := Nat.pos_of_ne_zero fun hB0 ↦ by rw [hB0, mul_zero] at hAB_pos; omega
  have hcop_AB : Nat.Coprime A B := by
    refine Nat.coprime_of_dvd fun q hq hqA hqB ↦ ?_
    have hq_pk1 : q ∣ P.p ^ k + 1 := by
      rw [← h2B]
      exact dvd_mul_of_dvd_right hqB 2
    have h1 : 1 + (P.p - 1) * A = P.p ^ k := by
      have hsub : k - 1 + 1 = k := by omega
      have h := one_add_pred_mul_sigma_one_prime_pow P.hp_prime (k - 1)
      rwa [hsub] at h
    have hq_lhs : q ∣ (P.p - 1) * A := dvd_mul_of_dvd_right hqA (P.p - 1)
    have hq_2 : q ∣ 2 := by
      have hsum : (P.p - 1) * A + 2 = P.p ^ k + 1 := by omega
      rw [← hsum] at hq_pk1
      exact (Nat.dvd_add_right hq_lhs).mp hq_pk1
    have hq_eq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq_2
    rw [hq_eq2] at hqA
    exact (Nat.not_even_iff_odd.mpr hA_odd) (even_iff_two_dvd.mpr hqA)
  obtain ⟨sA, sB, x, y, hsA_pos, hsB_pos, hx_pos, hy_pos, hsA_sf, hsB_sf, hcop_s, hcop_xy,
      hA_fac, hB_fac, hs_eq, hv_eq⟩ :=
    coprime_sq_mul_squarefree_factor_ag5 hcop_AB hA_pos hB_pos P.hs_squarefree P.hs_pos P.hv_pos
      hAB_eq
  have hsA_odd : Odd sA := odd_of_dvd_odd_ag5 hA_odd ⟨x ^ 2, hA_fac⟩
  have hsB_odd : Odd sB := odd_of_dvd_odd_ag5 hB_odd ⟨y ^ 2, hB_fac⟩
  have hpk1_fac : P.p ^ k + 1 = 2 * sB * y ^ 2 := by
    calc
      P.p ^ k + 1 = 2 * B := h2B.symm
      _ = 2 * (sB * y ^ 2) := by rw [hB_fac]
      _ = 2 * sB * y ^ 2 := by ring
  have hsA_ne1 : sA ≠ 1 := by
    intro hsA1
    have hx2 : σ 1 (P.p ^ (k - 1)) = x ^ 2 := by
      change A = x ^ 2
      rw [hA_fac, hsA1, one_mul]
    exact no_sq_sigma_prime_pow_even_of_prime_ge_five P.hp_prime (hp5_ag5 P) hk_odd hk3 hx2
  have hsA_ge3 : 3 ≤ sA := by
    have := Nat.odd_iff.mp hsA_odd
    omega
  have hsA_ω1 : 1 ≤ omega sA := by
    unfold omega
    exact Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
  have hcop_sA_p1 : Nat.Coprime sA (P.p + 1) := by
    have hcop_A2 : Nat.Coprime A 2 :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2A ↦
        (Nat.not_even_iff_odd.mpr hA_odd) (even_iff_two_dvd.mpr h2A)).symm
    have hcop_A_2B : Nat.Coprime A (2 * B) := hcop_A2.mul_right hcop_AB
    have hp1_dvd_2B : P.p + 1 ∣ 2 * B := by
      rw [h2B]
      exact add_one_dvd_pow_add_one_of_odd_ag5 hk_odd
    exact (hcop_A_2B.coprime_dvd_right hp1_dvd_2B).coprime_dvd_left ⟨x ^ 2, hA_fac⟩
  have hs_not_dvd_p1 : ¬ (P.s ∣ P.p + 1) := by
    intro hs_dvd
    have hsA_dvd_p1 : sA ∣ P.p + 1 := dvd_trans ⟨sB, hs_eq⟩ hs_dvd
    have hsA_dvd_one : sA ∣ 1 := by
      rw [← hcop_sA_p1.gcd_eq_one]
      exact Nat.dvd_gcd dvd_rfl hsA_dvd_p1
    have := Nat.le_of_dvd (by decide : 0 < 1) hsA_dvd_one
    omega
  have hsA_pf_spec : ∀ q ∈ sA.primeFactors,
      q ∈ P.s.primeFactors ∧ ¬ (q ∣ P.p + 1) ∧
      ∃ c : ℕ, c ∣ k ∧ Odd c ∧ 3 ≤ c ∧
        (q : ℤ) ∣ (Polynomial.cyclotomic c ℤ).eval (P.p : ℤ) ∧
        (q % c = 1 ∨
          (q ∣ c ∧ (∀ r ∈ c.primeFactors, r ≤ q) ∧
            ¬ ((q : ℤ) ^ 2 ∣ (Polynomial.cyclotomic c ℤ).eval (P.p : ℤ)))) := by
    intro q hq
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd_sA : q ∣ sA := Nat.dvd_of_mem_primeFactors hq
    have hq_mem_s : q ∈ P.s.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq_prime, dvd_trans hq_dvd_sA ⟨sB, hs_eq⟩, P.hs_pos.ne'⟩
    have hq_ndvd_p1 : ¬ (q ∣ P.p + 1) := fun hqp1 ↦
      hq_prime.not_dvd_one
        (by rw [← hcop_sA_p1.gcd_eq_one]; exact Nat.dvd_gcd hq_dvd_sA hqp1)
    have hq_dvd_A : q ∣ σ 1 (P.p ^ (k - 1)) := dvd_trans hq_dvd_sA ⟨x ^ 2, hA_fac⟩
    have hsub_k : k - 1 + 1 = k := by omega
    have hq_dvd_prod :
        (q : ℤ) ∣ ∏ c ∈ k.divisors.erase 1, (Polynomial.cyclotomic c ℤ).eval (P.p : ℤ) := by
      rw [← hsub_k, ← cyclotomic_sigma_factorization P.p (k - 1) P.hp_prime]
      exact Int.natCast_dvd_natCast.mpr hq_dvd_A
    obtain ⟨c, hc_mem, hq_dvd_phi⟩ :=
      prime_dvd_finset_prod_int_ag5 (k.divisors.erase 1)
        (fun c ↦ (Polynomial.cyclotomic c ℤ).eval (P.p : ℤ)) hq_prime hq_dvd_prod
    rcases Finset.mem_erase.mp hc_mem with ⟨hc_ne1, hc_div⟩
    have hc_dvd_k : c ∣ k := Nat.dvd_of_mem_divisors hc_div
    have hc_odd : Odd c := odd_of_dvd_odd_ag5 hk_odd hc_dvd_k
    have hc3 : 3 ≤ c := by
      have := Nat.odd_iff.mp hc_odd
      omega
    exact ⟨hq_mem_s, hq_ndvd_p1, c, hc_dvd_k, hc_odd, hc3, hq_dvd_phi,
      cyclotomic_prime_dvd_intrinsic_or_mod_eq_one P.hp_prime hp_odd hc3 hq_prime hq_dvd_phi⟩
  have hmod8_branch : P.p % 8 = 5 → 3 ≤ sB ∧ sB % 4 = 3 ∧ 2 ≤ omega P.s ∧ 15 ≤ P.s := by
    intro hp8
    rcases hk_odd with ⟨t, ht⟩
    have hpk_mod8 : P.p ^ k % 8 = 5 := by
      rw [Nat.pow_mod, hp8, ht]
      exact five_pow_odd_mod_eight_ag5 t
    have hB_mod4 : B % 4 = 3 := by omega
    have hy_odd : Odd y := odd_of_dvd_odd_ag5 hB_odd ⟨sB * y, by rw [hB_fac]; ring⟩
    have hy2_mod4 : y ^ 2 % 4 = 1 := by
      have hym2 := Nat.odd_iff.mp hy_odd
      have hcases : y % 4 = 1 ∨ y % 4 = 3 := by omega
      rw [sq, Nat.mul_mod]
      rcases hcases with h1 | h3
      · rw [h1]
      · rw [h3]
    have hsB_mod4 : sB % 4 = 3 := by
      have hmul_mod : (sB * y ^ 2) % 4 = 3 := by rwa [← hB_fac]
      rw [Nat.mul_mod, hy2_mod4, mul_one, Nat.mod_mod] at hmul_mod
      exact hmul_mod
    have hsB_ge3 : 3 ≤ sB := by omega
    have hsB_ω1 : 1 ≤ omega sB := by
      unfold omega
      exact Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
    have hdisj : Disjoint sA.primeFactors sB.primeFactors := by
      refine Finset.disjoint_left.mpr fun q hqA hqB ↦ ?_
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hqA
      exact hq_prime.not_dvd_one
        (by
          rw [← hcop_s.gcd_eq_one]
          exact Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hqA) (Nat.dvd_of_mem_primeFactors hqB))
    have hω_s : 2 ≤ omega P.s := by
      unfold omega at hsA_ω1 hsB_ω1 ⊢
      rw [hs_eq, Nat.primeFactors_mul hsA_pos.ne' hsB_pos.ne', Finset.card_union_of_disjoint hdisj]
      omega
    have hs_ge15 : 15 ≤ P.s := by
      rw [hs_eq]
      by_cases hsA3 : sA = 3
      · have hsB_ne3 : sB ≠ 3 := fun hsB3 ↦ by
          rw [hsA3, hsB3] at hcop_s
          exact absurd hcop_s (by decide)
        have hsB_ge5 : 5 ≤ sB := by omega
        calc
          15 = 3 * 5 := by decide
          _ ≤ sA * sB := Nat.mul_le_mul (by omega) hsB_ge5
      · have hsA_ge5 : 5 ≤ sA := by
          have := Nat.odd_iff.mp hsA_odd
          omega
        calc
          15 = 5 * 3 := by decide
          _ ≤ sA * sB := Nat.mul_le_mul hsA_ge5 hsB_ge3
    exact ⟨hsB_ge3, hsB_mod4, hω_s, hs_ge15⟩
  exact ⟨hk_odd, hk3, hk_eq, sA, sB, x, y, hsA_pos, hsB_pos, hx_pos, hy_pos,
    hsA_sf, hsB_sf, hsA_odd, hsB_odd, hcop_s, hcop_xy, hs_eq, hv_eq,
    hA_fac, hpk1_fac, hsA_ge3, hsA_ω1, hcop_sA_p1, hs_not_dvd_p1, hsA_pf_spec, hmod8_branch⟩

/-- **[Block 1 — Theorem 4]** Unconditional existence, for every odd perfect number with
`5 ≤ P.α`, of a prime factor `q ∈ P.s.primeFactors` coprime to `P.p + 1` dividing an odd
cyclotomic factor `Φ_c(P.p)` (`c ∣ (P.α + 1) / 2`, `Odd c`, `3 ≤ c`, with `q % c = 1 ∨ q ∣ c`). -/
theorem alpha_ge_five_exists_odd_cyclotomic_factor_of_s
    (n : ℕ) (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) :
    ∃ q ∈ P.s.primeFactors, ¬ (q ∣ P.p + 1) ∧
      ∃ c : ℕ, c ∣ (P.α + 1) / 2 ∧ Odd c ∧ 3 ≤ c ∧
        (q : ℤ) ∣ (Polynomial.cyclotomic c ℤ).eval (P.p : ℤ) ∧
        (q % c = 1 ∨ q ∣ c) := by
  obtain ⟨_, _, _, sA, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hsA_ge3, _, _, _, hsA_pf, _⟩ := alpha_ge_five_s_half_factorization n P hα5
  obtain ⟨q, hq_sA⟩ := Nat.nonempty_primeFactors.mpr (by omega : 1 < sA)
  obtain ⟨hq_s, hq_ndvd, c, hc_dvd, hc_odd, hc3, hq_phi, hmod⟩ := hsA_pf q hq_sA
  refine ⟨q, hq_s, hq_ndvd, c, hc_dvd, hc_odd, hc3, hq_phi, ?_⟩
  rcases hmod with h1 | ⟨hq_c, _, _⟩
  · exact Or.inl h1
  · exact Or.inr hq_c

end Strategy.Proofs
