module

public import OddPerfectRadical.Strategy.AlphaOneGeneratorTrack
public import OddPerfectRadical.Strategy.Proofs.RadicalAndSpoof
import Mathlib.Tactic.NormNum.Prime

/-!
# Unconditional `α = 1` Euler-Prime Generator and Dris Window
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Polynomial
open scoped sigma

private theorem odd_of_mem_m_primeFactors {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hq : q ∈ P.m.primeFactors) : Odd q := by
  have hqdvd : q ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq) (by decide)) _
  rcases Nat.even_or_odd q with hev | hod
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hodd)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hev) hqdvd))
  · exact hod

private theorem sigma_prime_pow_pos {q : ℕ} (hq : q.Prime) (e : ℕ) : 0 < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos e)⟩


private theorem prime_dvd_finset_prod_nat {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    {r : ℕ} (hr : r.Prime) (hdvd : r ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, r ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hdvd hr.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hr.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hri⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hri⟩

private theorem prime_dvd_finset_prod_int {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    {r : ℕ} (hr : r.Prime) (hdvd : (r : ℤ) ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, (r : ℤ) ∣ f i := by
  classical
  have hr_int : Prime (r : ℤ) := Nat.prime_iff_prime_int.mp hr
  induction s using Finset.induction_on with
  | empty => exact absurd hdvd hr_int.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hr_int.dvd_or_dvd hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hri⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hri⟩

/-- **[Track 5.2 — Theorem 5a (Anti-*spoof* uniqueness of the generating prime `q_*` for `α = 1`)]**:
For every odd perfect number with `α = 1`, there exists a **unique** `q₀ ∈ P.m.primeFactors`
such that `P.p ∣ σ 1 (q₀ ^ (2 * v_{q₀}(m)))`, with `P.p ‖ σ 1 (q₀ ^ (2 * v_{q₀}(m)))`,
`2 * P.p < 3 * q₀ ^ (2 * v_{q₀}(m))`, `σ 1 (q ^ (2 * v_q(m))) ∣ P.index` for all `q ≠ q₀`,
and a cyclotomic factor `Φ_c(q₀)` (`3 ≤ c`) divisible by `P.p`. -/
theorem alpha_one_unique_euler_generator : GoalAlphaOneUniqueEulerGeneratorStmt := by
  intro n hodd _ P hα1
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 hm_pos.ne'
  have hσm_eq : σ 1 (P.m ^ 2) = P.p * P.index := by
    have h := P.hsigma_m
    change σ 1 (P.m ^ 2) = P.p ^ P.α * P.s * P.u ^ 2 at h
    rw [h, hα1, pow_one]
    dsimp only [OddPerfectParams.index]
    ring
  have hσm_prod : σ 1 (P.m ^ 2) = ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) := by
    rw [sigma_one_eq_prod_primeFactors hm20, Nat.primeFactors_pow P.m (by decide)]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    rw [Nat.factorization_pow]
    simp
  have hp_not_dvd_d : ¬ (P.p ∣ P.index) := by
    intro hpd
    have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]
      rw [← P.hgcd_eq]
      exact Nat.gcd_dvd_left _ _
    have hp_dvd_m : P.p ∣ P.m := P.hp_prime.dvd_of_dvd_pow (dvd_trans hpd hd_dvd_m2)
    exact P.hp_prime.not_dvd_one (by rw [← P.hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hp_dvd_m)
  have hp2_not_dvd_σm : ¬ (P.p ^ 2 ∣ σ 1 (P.m ^ 2)) := by
    intro hsq
    rw [hσm_eq, sq] at hsq
    exact hp_not_dvd_d ((Nat.mul_dvd_mul_iff_left P.hp_prime.pos).mp hsq)
  have hp_dvd_prod : P.p ∣ ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) := by
    rw [← hσm_prod, hσm_eq]
    exact dvd_mul_right P.p P.index
  obtain ⟨q₀, hq₀_mem, hp_dvd_q₀⟩ :=
    prime_dvd_finset_prod_nat P.m.primeFactors _ P.hp_prime hp_dvd_prod
  have huniq : ∀ q ∈ P.m.primeFactors, P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)) → q = q₀ := by
    intro q hq hp_dvd_q
    by_contra hne
    have hsub : ({q, q₀} : Finset ℕ) ⊆ P.m.primeFactors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hprod_dvd :
        σ 1 (q ^ (2 * P.m.factorization q)) * σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∣ σ 1 (P.m ^ 2) := by
      have hpair :
          ∏ x ∈ ({q, q₀} : Finset ℕ), σ 1 (x ^ (2 * P.m.factorization x)) =
            σ 1 (q ^ (2 * P.m.factorization q)) * σ 1 (q₀ ^ (2 * P.m.factorization q₀)) :=
        Finset.prod_pair hne
      rw [hσm_prod, ← hpair]
      exact Finset.prod_dvd_prod_of_subset {q, q₀} P.m.primeFactors _ hsub
    have hp2_dvd : P.p ^ 2 ∣ σ 1 (P.m ^ 2) := by
      rw [sq]
      exact dvd_trans (mul_dvd_mul hp_dvd_q hp_dvd_q₀) hprod_dvd
    exact hp2_not_dvd_σm hp2_dvd
  have hnot_sq_q₀ : ¬ (P.p ^ 2 ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) := by
    intro hsq
    have hq₀_dvd : σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∣ σ 1 (P.m ^ 2) := by
      rw [hσm_prod]
      exact Finset.dvd_prod_of_mem _ hq₀_mem
    exact hp2_not_dvd_σm (dvd_trans hsq hq₀_dvd)
  have hq₀_prime : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_mem
  have hq₀_odd : Odd q₀ := odd_of_mem_m_primeFactors hodd P hq₀_mem
  have hq₀_ge3 : 3 ≤ q₀ := by
    have := hq₀_prime.two_le
    have := Nat.odd_iff.mp hq₀_odd
    omega
  have h2p_lt : 2 * P.p < 3 * q₀ ^ (2 * P.m.factorization q₀) := by
    have hσ_pos := sigma_prime_pow_pos hq₀_prime (2 * P.m.factorization q₀)
    have hp_le_σ : P.p ≤ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := Nat.le_of_dvd hσ_pos hp_dvd_q₀
    have hpred := pred_mul_sigma_one_prime_pow_lt hq₀_prime (2 * P.m.factorization q₀)
    have hle : 2 * q₀ ≤ 3 * (q₀ - 1) := by omega
    have hmul : (q₀ - 1) * (2 * σ 1 (q₀ ^ (2 * P.m.factorization q₀))) <
        (q₀ - 1) * (3 * q₀ ^ (2 * P.m.factorization q₀)) := by
      calc
        (q₀ - 1) * (2 * σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
          = 2 * ((q₀ - 1) * σ 1 (q₀ ^ (2 * P.m.factorization q₀))) := by ring
        _ < 2 * (q₀ * q₀ ^ (2 * P.m.factorization q₀)) := Nat.mul_lt_mul_of_pos_left hpred (by decide)
        _ = (2 * q₀) * q₀ ^ (2 * P.m.factorization q₀) := by ring
        _ ≤ (3 * (q₀ - 1)) * q₀ ^ (2 * P.m.factorization q₀) := Nat.mul_le_mul_right _ hle
        _ = (q₀ - 1) * (3 * q₀ ^ (2 * P.m.factorization q₀)) := by ring
    have h2σ_lt := Nat.lt_of_mul_lt_mul_left hmul
    omega
  have hother_dvd : ∀ q ∈ P.m.primeFactors, q ≠ q₀ → σ 1 (q ^ (2 * P.m.factorization q)) ∣ P.index := by
    intro q hq hne
    have hq_dvd_σm : σ 1 (q ^ (2 * P.m.factorization q)) ∣ P.p * P.index := by
      rw [← hσm_eq, hσm_prod]
      exact Finset.dvd_prod_of_mem _ hq
    have hp_not_dvd_q : ¬ (P.p ∣ σ 1 (q ^ (2 * P.m.factorization q))) := fun hd ↦ hne (huniq q hq hd)
    have hcop_pq : Nat.Coprime (σ 1 (q ^ (2 * P.m.factorization q))) P.p :=
      (P.hp_prime.coprime_iff_not_dvd.mpr hp_not_dvd_q).symm
    exact hcop_pq.dvd_of_dvd_mul_left hq_dvd_σm
  have hcyc : ∃ c ∈ (2 * P.m.factorization q₀ + 1).divisors,
      3 ≤ c ∧ (P.p : ℤ) ∣ (Polynomial.cyclotomic c ℤ).eval (q₀ : ℤ) ∧
      (P.p % c = 1 ∨ (P.p ∣ c ∧ ∀ p' ∈ c.primeFactors, p' ≤ P.p)) := by
    have hp_dvd_Z : (P.p : ℤ) ∣ (σ 1 (q₀ ^ (2 * P.m.factorization q₀)) : ℤ) :=
      Int.natCast_dvd_natCast.mpr hp_dvd_q₀
    rw [cyclotomic_sigma_factorization q₀ (2 * P.m.factorization q₀) hq₀_prime] at hp_dvd_Z
    obtain ⟨c, hc_mem, hp_dvd_phi⟩ :=
      prime_dvd_finset_prod_int _ _ P.hp_prime hp_dvd_Z
    have hc_ne1 : c ≠ 1 := (Finset.mem_erase.mp hc_mem).1
    have hc_div : c ∈ (2 * P.m.factorization q₀ + 1).divisors := Finset.mem_of_mem_erase hc_mem
    have hc_dvd_odd : c ∣ 2 * P.m.factorization q₀ + 1 := (Nat.mem_divisors.mp hc_div).1
    have hc_ne0 : c ≠ 0 := by
      intro h0; rw [h0, zero_dvd_iff] at hc_dvd_odd; omega
    have hc_ne2 : c ≠ 2 := by
      intro h2; rw [h2] at hc_dvd_odd; omega
    have hc_ge3 : 3 ≤ c := by omega
    rcases cyclotomic_prime_dvd_intrinsic_or_mod_eq_one hq₀_prime hq₀_odd hc_ge3 P.hp_prime
      hp_dvd_phi with hmod | ⟨hdvd_c, hmax_c, _⟩
    · exact ⟨c, hc_div, hc_ge3, hp_dvd_phi, Or.inl hmod⟩
    · exact ⟨c, hc_div, hc_ge3, hp_dvd_phi, Or.inr ⟨hdvd_c, hmax_c⟩⟩
  exact ⟨q₀, hq₀_mem, hp_dvd_q₀, huniq, hnot_sq_q₀, h2p_lt, hother_dvd, hcyc⟩

instance : GoalAlphaOneUniqueEulerGenerator := ⟨alpha_one_unique_euler_generator⟩

/-- **[Track 5.2 — Theorem 5b (Anti-*spoof* test on `descartesSpoof`)]**:
Unlike any true odd perfect number with `α = 1`, the formal Euler base `22021` of
Descartes's *spoof* divides `∏_{q ∈ {3, 7, 11, 13}} σ(q ^ 2)` but does not divide any individual
component `σ(q ^ 2)` (since `22021 = 19 ^ 2 * 61` splits across `σ(7 ^ 2)`, `σ(11 ^ 2)`, and
`σ(13 ^ 2)`). -/
theorem descartesSpoof_violates_unique_generator :
    (∀ q ∈ ({3, 7, 11, 13} : Finset ℕ), ¬ (22021 ∣ σ 1 (q ^ 2))) ∧
    22021 ∣ ∏ q ∈ ({3, 7, 11, 13} : Finset ℕ), σ 1 (q ^ 2) := by
  have h3 : σ 1 (3 ^ 2) = 13 := by
    rw [sigma_one_prime_pow (by norm_num : Nat.Prime 3)]; simp [sum_range_succ]
  have h7 : σ 1 (7 ^ 2) = 57 := by
    rw [sigma_one_prime_pow (by norm_num : Nat.Prime 7)]; simp [sum_range_succ]
  have h11 : σ 1 (11 ^ 2) = 133 := by
    rw [sigma_one_prime_pow (by norm_num : Nat.Prime 11)]; simp [sum_range_succ]
  have h13 : σ 1 (13 ^ 2) = 183 := by
    rw [sigma_one_prime_pow (by norm_num : Nat.Prime 13)]; simp [sum_range_succ]
  constructor
  · intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · rw [h3]; omega
    · rw [h7]; omega
    · rw [h11]; omega
    · rw [h13]; omega
  · have hprod : ∏ q ∈ ({3, 7, 11, 13} : Finset ℕ), σ 1 (q ^ 2) = 13 * 57 * 133 * 183 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton, h3, h7, h11, h13]
      ring
    rw [hprod]
    exact ⟨819, by norm_num⟩

/-- **[Track 5.2 — Theorem 6 (Tightening of the Dris window for `α = 1`)]**:
Under `AcquaahKonyaginUpperBoundStmt`, every odd perfect number with `α = 1` satisfies
`P.v < P.u`, `4 * P.s * P.v ^ 2 ≤ 3 * P.s * P.u ^ 2 + 3`, and `2 * P.p < 3 * P.index + 2`. -/
theorem alpha_one_dris_window : GoalAlphaOneDrisWindowStmt := by
  intro hAK n hodd hperf P hα1
  have ⟨hsq_lt, hlin_lt⟩ := alpha_one_euler_prime_sq_lt_three_m_sq hAK n hodd hperf P hα1
  have hp1_eq : P.p + 1 = 2 * P.s * P.v ^ 2 := by
    have h := P.hsigma_p
    rw [hα1, pow_one, sigma_one_apply, P.hp_prime.divisors,
      Finset.sum_pair P.hp_prime.ne_one.symm, add_comm] at h
    exact h
  have hv_le_u : P.v ≤ P.u := by
    have hmul : (2 * P.s * P.v) * P.v ≤ (2 * P.s * P.v) * P.u := by
      have : 2 * P.s * P.v ^ 2 ≤ 2 * P.m := by omega
      calc
        (2 * P.s * P.v) * P.v = 2 * P.s * P.v ^ 2 := by ring
        _ ≤ 2 * P.m := this
        _ = (2 * P.s * P.v) * P.u := by dsimp only [OddPerfectParams.m]; ring
    exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (Nat.mul_pos (by decide) P.hs_pos) P.hv_pos)
  have hv_ne_u : P.v ≠ P.u := by
    intro hvu
    have h2m : P.p + 1 = 2 * P.m := by
      rw [hp1_eq]
      dsimp only [OddPerfectParams.m]
      rw [hvu]
      ring
    have hm_le3 : P.m ≤ 3 := by
      by_contra hm_ge4
      have hge4 : 4 ≤ P.m := by omega
      have hcontra : 3 * P.m ^ 2 ≤ P.p ^ 2 := by nlinarith
      omega
    have hn_le : n ≤ 45 := by
      have hp_le5 : P.p ≤ 5 := by omega
      have hn_eq := P.hn_eq
      rw [hα1, pow_one] at hn_eq
      nlinarith
    exact no_odd_perfect_below_3185325 n (by omega) hodd hperf
  have hv_lt_u : P.v < P.u := lt_of_le_of_ne hv_le_u hv_ne_u
  have hsv2_pos : 0 < P.s * P.v ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have h4sv2_lt : 4 * P.s * P.v ^ 2 < 3 * P.s * P.u ^ 2 + 4 := by
    have hexp_p : (P.p + 1) ^ 2 = P.p ^ 2 + 2 * P.p + 1 := by ring
    have hstep1 : 4 * (P.s * P.v ^ 2) ^ 2 <
        3 * (P.s * P.v ^ 2) * (P.s * P.u ^ 2) + 4 * (P.s * P.v ^ 2) := by
      have hm2_eq : P.m ^ 2 = (P.s * P.v ^ 2) * (P.s * P.u ^ 2) := by
        dsimp only [OddPerfectParams.m]; ring
      rw [hm2_eq] at hsq_lt
      nlinarith
    have hmul_lt : (4 * P.s * P.v ^ 2) * (P.s * P.v ^ 2) <
        (3 * P.s * P.u ^ 2 + 4) * (P.s * P.v ^ 2) := by
      calc
        (4 * P.s * P.v ^ 2) * (P.s * P.v ^ 2) = 4 * (P.s * P.v ^ 2) ^ 2 := by ring
        _ < 3 * (P.s * P.v ^ 2) * (P.s * P.u ^ 2) + 4 * (P.s * P.v ^ 2) := hstep1
        _ = (3 * P.s * P.u ^ 2 + 4) * (P.s * P.v ^ 2) := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul_lt
  have h4le : 4 * P.s * P.v ^ 2 ≤ 3 * P.s * P.u ^ 2 + 3 := by omega
  have h2p_lt : 2 * P.p < 3 * P.index + 2 := by
    have h2p2 : 2 * P.p + 2 = 4 * P.s * P.v ^ 2 := by
      rw [← mul_add_one, hp1_eq]
      ring
    have h3d : 3 * P.index = 3 * P.s * P.u ^ 2 := by
      dsimp only [OddPerfectParams.index]
      ring
    omega
  exact ⟨hv_lt_u, h4le, h2p_lt⟩

instance : GoalAlphaOneDrisWindow := ⟨alpha_one_dris_window⟩

/-- **[Track 5.2 — Unconditional corollary of B2]** For every odd perfect number with `α = 1`,
we unconditionally have `P.v < P.u`, `4 * P.s * P.v ^ 2 ≤ 3 * P.s * P.u ^ 2 + 3`, and
`2 * P.p < 3 * P.index + 2` (discharged via `Assumptions.Proofs.acquaah_konyagin_upper_bound`). -/
theorem alpha_one_dris_window_unconditional
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1) :
    P.v < P.u ∧
    4 * P.s * P.v ^ 2 ≤ 3 * P.s * P.u ^ 2 + 3 ∧
    2 * P.p < 3 * P.index + 2 :=
  alpha_one_dris_window acquaah_konyagin_upper_bound n hodd hperf P hα1

end Strategy.Proofs
