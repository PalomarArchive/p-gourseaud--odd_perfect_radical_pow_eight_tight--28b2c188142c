# Explicit 5/8 Radical Bound for Perfect Numbers

[![CI](https://github.com/p-gourseaud/odd_perfect_radical_pow_eight_tight/actions/workflows/ci.yml/badge.svg)](https://github.com/p-gourseaud/odd_perfect_radical_pow_eight_tight/actions/workflows/ci.yml)

Standalone, unconditional Lean 4 formalization of explicit exponent-$5/8$ upper bounds on the radical $\mathrm{rad}(n) = \prod_{p \mid n} p$ of perfect numbers (`Nat.Perfect n`), packaged for verification with `lake comparator` and registration on [Palomar](https://palomar-registry.org/) ([submission form](https://submit.palomar-registry.org/)).

This proof first appeared in the author's parent Lean 4 repository [`p-gourseaud/perfect-number`](https://github.com/p-gourseaud/perfect-number) (commit `089c209117ee2b6b83250237c81bbec36589a9d4`, file `strategy/Strategy/Proofs/RadicalRegimeTight.lean`, declarations `odd_perfect_radical_pow_eight_tight_v4` and `perfect_radical_pow_eight_tight_v4_all_perfect`). The present repository extracts only its minimal unconditional dependency closure (omitting all unrelated and conditional modules) for standalone `lake comparator` verification.

## Main Statements (`Challenge.lean`)

All statements in [`Challenge.lean`](Challenge.lean) use exclusively standard Mathlib definitions (`Nat.Perfect`, `Odd`, `Nat.primeFactors`, `Finset.prod`), with zero custom definitions and zero external hypotheses:

1. **Odd perfect numbers** (`OddPerfectRadical.odd_perfect_radical_pow_eight`):
   $$\forall n \in \mathbb{N},\quad \mathrm{Odd}(n) \implies \mathrm{Perfect}(n) \implies 2{,}621{,}440 \cdot \left(\prod_{p \mid n} p\right)^8 < n^5.$$
2. **All perfect numbers above $33{,}550{,}336$** (`OddPerfectRadical.perfect_radical_pow_eight`):
   $$\forall n \in \mathbb{N},\quad \mathrm{Perfect}(n) \implies n > 33{,}550{,}336 \implies 2^{21} \cdot \left(\prod_{p \mid n} p\right)^8 < n^5.$$
3. **Threshold sharpness and constant near-optimality** (`OddPerfectRadical.perfect_radical_pow_eight_sharpness`):
   - $33{,}550{,}336 = 2^{12}(2^{13}-1)$ is perfect and violates $2^{21}\mathrm{rad}(n)^8 < n^5$ (its ratio $n^5/\mathrm{rad}(n)^8$ lies in $(8195, 8196)$), establishing exact sharpness of the threshold $33{,}550{,}336 < n$ for the coefficient $2^{21}$;
   - the next perfect number $8{,}589{,}869{,}056 = 2^{16}(2^{17}-1)$ satisfies $2{,}097{,}200 \cdot \mathrm{rad}(n)^8 < n^5 < 2{,}097{,}201 \cdot \mathrm{rad}(n)^8$, which rules out any integer coefficient $\ge 2{,}097{,}201$ and shows that $2^{21} = 2{,}097{,}152$ is near-optimal (within $0.0023\%$ of that upper limit).

## Literature Context

| Result | Exponent $\beta$ in $\mathrm{rad}(n) \ll n^\beta$ | Constant / Scope |
| :--- | :---: | :--- |
| Luca & Pomerance (2010) | $17/26 \approx 0.65385$ | Explicit $2$, all perfect $n$ |
| Acquaah & Konyagin (2012) | $2/3 \approx 0.66667$ | Explicit $2$, simplified proof via $P_1(n)^3 < 3n$ |
| Klurman (2016) | $9/14 \approx 0.64286$ | Implicit ($\ll$), all perfect $n$ |
| **This formalization** | **$5/8 = 0.625$** | **Explicit $2^{-21/8}$ for all perfect $n > 33{,}550{,}336$; $2{,}621{,}440^{-1/8}$ for all odd perfect $n$** |
| Bradley Arthur Taylor (Dec. 2026 preprint, Lean 4) | $73/122 \approx 0.59836 < 3/5$ | Explicit $\mathrm{rad}(n)^{122} \le 2^{100049} n^{73}$, all perfect $n$ |

This bound improves on the published journal exponents of Luca–Pomerance ($17/26$) and Klurman ($9/14$) with a small explicit constant (immediately yielding constant-$1$ odd-case corollaries $\mathrm{rad}(n)^{26} < n^{17}$ and $\mathrm{rad}(n)^{14} < n^9$). Taylor's independent December 2026 Lean 4 preprint (`hexagon:2612.01892v1`, `batchatco/opn-radical-threshold`) achieves the strongest asymptotic exponent ($73/122 < 3/5$) among the works compared here, overtaking $2^{21}\mathrm{rad}(n)^8 < n^5$ at $n = 2^{401477/13} \approx 10^{9296.7}$ (and $2{,}621{,}440\,\mathrm{rad}(n)^8 < n^5$ at $n \approx 10^{9297.1}$). Across the entire range $33{,}550{,}336 < n < 10^{9296}$ — spanning more than $7{,}700$ orders of magnitude above the Ochem–Rao (2012) computational lower bound $n > 10^{1500}$ — the explicit $5/8$ bound proved here is strictly tighter.

## Proof Architecture (`OddPerfectRadical/`)

The advertised statements use only standard natural-number definitions (`Nat.Perfect`, `Odd`, `Nat.primeFactors`, `Finset.prod`), and the proof is completely unconditional (`0 sorry`, standard axioms `[propext, Quot.sound, Classical.choice]`), combining elementary natural/integer arithmetic, cyclotomic factorizations and multiplicative unit-order arguments in `ZMod`, and kernel-checked Pocklington primality certificates:

- **Even perfect numbers** (`RadicalRegimeTight.lean`, Block 5): uses the Euclid–Euler decomposition $n = 2^k(2^{k+1}-1)$ (`even_perfect_decomp_v4c`). Cases $k \le 12$ give $n \le 33{,}550{,}336$; cases $k \in \{13, 14, 15\}$ are eliminated because $2^{k+1}-1 \in \{16383, 32767, 65535\}$ has proper divisors $3, 7, 3$; for $k \ge 16$, $2^{21}(2M)^8 = 2^{29} M^3 M^5 < 2^{5k} M^5 = n^5$.
- **Odd perfect numbers** (`RadicalRegimeTight.lean`, `odd_perfect_radical_pow_eight_tight_v4`): starts from Euler's form $n = p^\alpha m^2$ ($p \equiv \alpha \equiv 1 \pmod 4$, $\gcd(p, m) = 1$) and builds on machine-checked formalizations of Sylvester ($105 \nmid n$, $\omega(n) \ge 5$), Touchard, Acquaah–Konyagin ($P_1(n)^3 < 3n$), Kühnel ($\omega(n) \ge 6$), elementary lower bounds ($n \ge 10^{17}$, $m \ge 984{,}555$), Zelinsky–Roberts, and `EvenExponentsTight`:
  - **$\alpha \ge 5$, or $\alpha = 1$ with $e_q \ge 2$**: closed in `h1_and_alpha5_2pow21_v4` (where $q \in m.\mathrm{primeFactors}$ is the unique Euler-prime generator with $p \mid \sigma(q^{2 e_q})$ and $e_q = v_q(m)$), using $968{,}877\,\mathrm{rad}(n)^2 \le n$ for $\alpha \ge 5$ and $52{,}488\,\mathrm{rad}(n)^{12} < n^7$ together with $10^{17} \le n$ for $\alpha = 1, e_q \ge 2$.
  - **$\alpha = 1$ and $e_q = 1$ ($p \mid q^2 + q + 1$)**: `q_dvd_h_contra_v4` rules out $q \mid s v^2$, forcing $q^2 \mid \prod_{r \in m.\mathrm{primeFactors} \setminus \{q\}} \sigma(r^{2 f_r})$ where $f_r = v_r(m) \ge 1$. By `prime_sq_dvd_finset_prod_v4`, this splits into a single-factor case ($q^2 \mid \sigma(r^{2f})$ for some $r \ne q$) and a two-factor case ($q \mid \sigma(r_1^{2f_1})$ and $q \mid \sigma(r_2^{2f_2})$ for distinct $r_1, r_2 \ne q$), dispatching by exponent(s) $f_r$ into four branch closures:
    1. **`H2a`** ($f_r = 2$, `odd_perfect_branch_H2a_pow_eight_tight_v4`): closes $p \le 97$ via $225\,\mathrm{rad}(n)^2 \le pn$ and $n \ge 10^{17}$. For $p > 97$, combines the Brauer bound $3r\,\mathrm{rad}(n) \le pm$, the Euler-prime ratio bound $1{,}402{,}843\,p^3 < 7{,}082\,n$, and a $q \bmod 3$ split: $361p \le 127q^2$ for $q \equiv 1 \pmod 3$, while for $q \equiv 2 \pmod 3$ it splits on whether $q^2 \mid \sigma(r^4)$ (closing directly when it does, and otherwise choosing a second prime $t \ne r$ with $q \mid \sigma(t^{2 e_t})$ whose exponent $e_t \ge 2$ in $m$ is forced by `not_dvd_phi3_of_prime_mod_three_eq_two_v4` via the order of a unit in $(\mathrm{ZMod}\,q)^\times$, upgrading the radical bound to $5r\,\mathrm{rad}(n) \le pm$).
    2. **`H2b`** ($f_r \ge 3$, `odd_perfect_branch_H2b_pow_eight_tight_v4`): closes $f = 3$ via the Hagis–McDaniel cubic bound $3r^2\,\mathrm{rad}(n) \le pm$ (`h2b_f3_2pow21_v4`) and $f = 4$ via $\sigma(r^8) = (r^2+r+1)(r^6+r^3+1)$. For $f \ge 5$, handles $q \equiv 2 \pmod 3$ by splitting on whether $q^2 \mid \sigma(r^{2f})$ (closing directly when it does, and otherwise choosing a second prime $t \ne r$ with $q \mid \sigma(t^{2 e_t})$ whose exponent $e_t \ge 2$ in $m$ is forced by `not_dvd_phi3_of_prime_mod_three_eq_two_v4`, upgrading the radical bound to $3r^{f-1}\,\mathrm{rad}(n) \le pm$), and handles $q \equiv 1 \pmod 3$ via the 3-adic generalized Brauer lemma `three_mul_pow_pred_mul_radical_le_of_mod_three_eq_one` ($3r^{f-1}\mathrm{rad}(n) \le pm$ whenever $r \notin \{3, 13, 61\}$, derived from $27 \nmid \sigma(m^2)$ when $v_3(m)=1$). For the exceptional bases $r \in \{3, 13, 61\}$ with $v_t(m) = 1$ for all $t \ne r$: $(3,5)$ is excluded by factoring $\sigma(3^{10}) = 23 \cdot 3851$; $r = 3, f \ge 6$ uses the boosted bound $5 \cdot 3^{12} \cdot 7^{24} \le n$; $r \in \{13, 61\}, f \ge 7$ closes directly; and the four residual subcases $(r, f) \in \{(13,5), (13,6), (61,5), (61,6)\}$ are refuted against $27 \nmid \sigma(m^2)$ using squarefree **Pocklington primality certificates** (`prime_of_pocklington_sqfree_v4`, proved via unit orders in $(\mathrm{ZMod}\,p)^\times$) to verify primality of the specific divisor-sum primes $246{,}247$, $264{,}031$, $13{,}267$, and $187{,}123$ (analogous Pocklington primality checks are also used in supporting `EvenExponentsTight` leaves).
    3. **`C1`** (single-factor exponent-one case $f_r = 1$, $q^2 \mid r^2 + r + 1$, `odd_perfect_case_C1_dichotomy_v4`): rules out $q = 3$ (via $9 \nmid r^2 + r + 1$) and excludes $q \equiv 2 \pmod 3$ via `not_dvd_phi3_of_prime_mod_three_eq_two_v4`, which lifts $r$ to a unit in $(\mathrm{ZMod}\,q)^\times$ of multiplicative order $3$ to force $3 \mid q - 1$, yielding $q \equiv 1 \pmod 3$ and sharper Euler-prime bounds ($p = 61$ when $q = 13$, or $361p \le 127q^2$ for $q \ge 19$). It refutes $r^2 \mid sv^2$, closes $r \nmid sv^2$ directly via $p^4 < 3n$, and when $r \mid sv^2$ invokes `c1_chain_descent_v4`: a terminating recursion (decreasing measure $|m.\mathrm{primeFactors}| - |L|$) along a duplicate-free chain $L$ of distinct exponent-one prime factors of $m$ dividing $sv^2$ linked by `ChainPred_v4` ($x_{\mathrm{next}} \mid \sigma(x_{\mathrm{curr}}^2)$). At each step, choosing a prime $t \ne \mathrm{curr}$ with $\mathrm{curr} \mid \sigma(t^{2 e_t})$ either closes the branch ($e_t \ge 2$ via Brauer/Hagis–McDaniel, $t = q$ contradiction, cycle $t \in L$ giving $p^4 < 9n$, $t^2 \mid sv^2$ contradiction, or exit $t \nmid sv^2$ giving $2p^4 < 9n$) or extends the chain to $t :: L$, giving $16{,}566{,}357\,\mathrm{rad}(n)^8 < n^5$ throughout.
    4. **`C2`** (two-factor exponent-one case $f_{r_1} = f_{r_2} = 1$, $q \mid r_1^2 + r_1 + 1$ and $q \mid r_2^2 + r_2 + 1$ with $r_1 < r_2$, `odd_perfect_case_C2_dichotomy_v4`): closes $q < 17$ directly via $p \le 61$; for $q \ge 17$, again uses the unit-order lemma `not_dvd_phi3_of_prime_mod_three_eq_two_v4` in $(\mathrm{ZMod}\,q)^\times$ to exclude $q \equiv 2 \pmod 3$, forcing $q \equiv 1 \pmod 3$ and $361p \le 127q^2$. It then splits on $v_{r_2}(sv^2)$: closing $r_2^2 \mid sv^2$ ($p^4 < 162n$) and $r_2 \nmid sv^2$ ($p^4 < 18n$) directly, and when $r_2 \mid sv^2$ with $r_2^2 \nmid sv^2$ selecting a prime $t \ne r_2$ with $r_2 \mid \sigma(t^{2 e_t})$ and closing $t = q$, $t = r_1$, and fresh $t \notin \{q, r_1, r_2\}$ (`odd_perfect_c2_fresh_t_p_pow_four_lt_two_mul`, $130{,}321\,p^4 < 258{,}064\,n < 2n$), giving $15{,}820{,}312\,\mathrm{rad}(n)^8 < n^5$ throughout.

## Repository Layout

- [`Challenge.lean`](Challenge.lean) — minimal statement-only surface audited by readers (44 lines, Mathlib imports only; deliberate `sorry`s).
- [`Solution.lean`](Solution.lean) — connects the three advertised declarations to their completed proofs (`0 sorry`, zero warnings).
- [`OddPerfectRadical.lean`](OddPerfectRadical.lean) & [`OddPerfectRadical/`](OddPerfectRadical/) — pruned unconditional proof library (37 modules) extracted from [`p-gourseaud/perfect-number`](https://github.com/p-gourseaud/perfect-number) (zero *abc* / RH / external conjecture code).
- [`comparator.json`](comparator.json) — configuration for `lake comparator`.
- [`formalization.yaml`](formalization.yaml) — Palomar v0.4 metadata including AI-assistance disclosure (Gemini 4 via Antigravity CLI).

## Local Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
lake exe cache get
lake build
./scripts/verify-comparator.sh
```

`./scripts/verify-comparator.sh` runs the toolchain's `lake comparator` inside a `bubblewrap` (`bwrap`) sandbox over Lean's default kernel as well as `nanoda_bin` and `con-ron`.

## Author & License

- **Author:** Pierre Gourseaud ([ORCID `0009-0007-6909-4737`](https://orcid.org/0009-0007-6909-4737))
- **License:** [Apache License 2.0](LICENSE)
