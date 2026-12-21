# Explicit 5/8 Radical Bound for Perfect Numbers

[![CI](https://github.com/p-gourseaud/odd_perfect_radical_pow_eight_tight/actions/workflows/ci.yml/badge.svg)](https://github.com/p-gourseaud/odd_perfect_radical_pow_eight_tight/actions/workflows/ci.yml)

Standalone, unconditional Lean 4 formalization of explicit exponent-$5/8$ upper bounds on the radical $\operatorname{rad}(n) = \prod_{p \mid n} p$ of perfect numbers (`Nat.Perfect n`), packaged for verification with `lake comparator` and registration on [Palomar](https://palomar-registry.org/) ([submission form](https://submit.palomar-registry.org/)).

## Main Statements (`Challenge.lean`)

All statements in [`Challenge.lean`](Challenge.lean) use exclusively standard Mathlib definitions (`Nat.Perfect`, `Odd`, `Nat.primeFactors`, `Finset.prod`), with zero custom definitions and zero external hypotheses:

1. **Odd perfect numbers** (`OddPerfectRadical.odd_perfect_radical_pow_eight`):
   $$\forall n \in \mathbb{N},\quad \operatorname{Odd}(n) \implies \operatorname{Perfect}(n) \implies 2{,}621{,}440 \cdot \left(\prod_{p \mid n} p\right)^8 < n^5.$$
2. **All perfect numbers above $33{,}550{,}336$** (`OddPerfectRadical.perfect_radical_pow_eight`):
   $$\forall n \in \mathbb{N},\quad \operatorname{Perfect}(n) \implies n > 33{,}550{,}336 \implies 2^{21} \cdot \left(\prod_{p \mid n} p\right)^8 < n^5.$$
3. **Sharpness of the threshold and constant** (`OddPerfectRadical.perfect_radical_pow_eight_sharpness`):
   - $33{,}550{,}336 = 2^{12}(2^{13}-1)$ is perfect and violates $2^{21}\operatorname{rad}(n)^8 < n^5$ (its ratio $n^5/\operatorname{rad}(n)^8$ lies in $(8195, 8196)$);
   - the next perfect number $8{,}589{,}869{,}056 = 2^{16}(2^{17}-1)$ satisfies $2{,}097{,}200 \cdot \operatorname{rad}(n)^8 < n^5 < 2{,}097{,}201 \cdot \operatorname{rad}(n)^8$, within $0.0023\%$ of $2^{21} = 2{,}097{,}152$.

## Literature Context

| Result | Exponent $\beta$ in $\operatorname{rad}(n) \ll n^\beta$ | Constant / Scope |
| :--- | :---: | :--- |
| Luca & Pomerance (2010) | $17/26 \approx 0.65385$ | Explicit $2$, all perfect $n$ |
| Acquaah & Konyagin (2012) | $2/3 \approx 0.66667$ | Explicit $2$, simplified proof via $P_1(n)^3 < 3n$ |
| Klurman (2016) | $9/14 \approx 0.64286$ | Implicit ($\ll$), all perfect $n$ |
| **This formalization** | **$5/8 = 0.625$** | **Explicit $2^{-21/8}$ for all perfect $n > 33{,}550{,}336$; $2{,}621{,}440^{-1/8}$ for all odd perfect $n$** |
| Bradley Arthur Taylor (Dec. 2026 preprint, Lean 4) | $73/122 \approx 0.59836 < 3/5$ | Explicit $\operatorname{rad}(n)^{122} \le 2^{100049} n^{73}$, all perfect $n$ |

This bound improves on the published journal exponents of Luca–Pomerance ($17/26$) and Klurman ($9/14$) with a small explicit constant (immediately yielding constant-$1$ odd-case corollaries $\operatorname{rad}(n)^{26} < n^{17}$ and $\operatorname{rad}(n)^{14} < n^9$). Taylor's independent December 2026 Lean 4 preprint (`hexagon:2612.01892v1`, `batchatco/opn-radical-threshold`) achieves a strictly better asymptotic exponent ($73/122 < 3/5$), overtaking $2^{21}\operatorname{rad}(n)^8 < n^5$ at $n = 2^{401477/13} \approx 10^{9296.7}$ (and $2{,}621{,}440\,\operatorname{rad}(n)^8 < n^5$ at $n \approx 10^{9297.1}$). Across the entire range $33{,}550{,}336 < n < 10^{9296}$ — spanning more than $7{,}700$ orders of magnitude above the Ochem–Rao (2012) computational lower bound $n > 10^{1500}$ — the explicit $5/8$ bound proved here is strictly tighter.

## Proof Architecture (`OddPerfectRadical/`)

The proof is completely unconditional and works in pure natural-number arithmetic (`0 sorry`, standard axioms `[propext, Quot.sound, Classical.choice]`):

- **Even perfect numbers** (`RadicalRegimeTight.lean`, Block 5): uses the Euclid–Euler decomposition $n = 2^k(2^{k+1}-1)$ (`even_perfect_decomp_v4c`). Cases $k \le 12$ give $n \le 33{,}550{,}336$; cases $k \in \{13, 14, 15\}$ are eliminated because $2^{k+1}-1 \in \{16383, 32767, 65535\}$ has proper divisors $3, 7, 3$; for $k \ge 16$, $2^{21}(2M)^8 = 2^{29} M^3 M^5 < 2^{5k} M^5 = n^5$.
- **Odd perfect numbers** (`RadicalRegimeTight.lean`, Blocks 0–4): starts from Euler's form $n = p^\alpha m^2$ ($p \equiv \alpha \equiv 1 \pmod 4$, $\gcd(p, m) = 1$) and builds on machine-checked formalizations of Sylvester ($105 \nmid n$, $\omega(n) \ge 5$), Touchard, Acquaah–Konyagin ($P_1(n)^3 < 3n$), Kühnel ($\omega(n) \ge 6$), elementary lower bounds ($n \ge 10^{17}$, $m \ge 984{,}555$), Zelinsky–Roberts, and `EvenExponentsTight`:
  - The regimes $\alpha \ge 5$, or $\alpha = 1$ with exponent $e_q \ge 2$ on the unique Euler-prime generator $q \mid m$ ($p \mid \sigma(q^{2e_q})$), are closed in `h1_and_alpha5_2pow21_v4`.
  - For $\alpha = 1$ and $e_q = 1$ ($p \mid q^2 + q + 1$), $q^2 \mid \sigma(m^2)$ splits into whether $q^2$ divides a single component $\sigma(r^{2f})$ (branches `H2a` for $f = 2$, `H2b` for $f \ge 3$, and `C1` for $f = 1$) or $q$ divides two distinct components $\sigma(r_1^{2f_1}), \sigma(r_2^{2f_2})$ (branch `C2`), resolved via 3-adic radical descent, Euler-prime ratio bounds, and explicit Pocklington-type estimates.

## Repository Layout

- [`Challenge.lean`](Challenge.lean) — minimal statement-only surface audited by readers (42 lines, Mathlib imports only; deliberate `sorry`s).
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
