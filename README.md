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
   - the next perfect number $8{,}589{,}869{,}056 = 2^{16}(2^{17}-1)$ satisfies $2{,}097{,}200 \cdot \operatorname{rad}(n)^8 < n^5 < 2{,}097{,}201 \cdot \operatorname{rad}(n)^8$, closely matching $2^{21} = 2{,}097{,}152$.

## Literature Context

| Result | Exponent $\beta$ in $\operatorname{rad}(n) \ll n^\beta$ | Constant / Scope |
| :--- | :---: | :--- |
| Luca & Pomerance (2010) | $17/26 \approx 0.65385$ | Explicit $2$, all perfect $n$ |
| Klurman (2016) | $9/14 \approx 0.64286$ | Implicit ($\ll$), all perfect $n$ |
| **This formalization** | **$5/8 = 0.625$** | **Explicit $2^{-21/8}$ for all perfect $n > 33{,}550{,}336$; $2{,}621{,}440^{-1/8}$ for all odd perfect $n$** |
| Bradley Arthur Taylor (Dec. 2026, Lean 4) | $73/122 \approx 0.59836 < 3/5$ | Explicit $\operatorname{rad}(n)^{122} \le 2^{100049} n^{73}$, all perfect $n$ |

Taylor's independent December 2026 Lean 4 bound (`hexagon:2612.01892v1`, `batchatco/opn-radical-threshold`) holds the best known asymptotic exponent ($73/122 < 3/5$), beating $5/8$ for $n > 2^{401477/13} \approx 10^{9296}$. For all $33{,}550{,}336 < n \lesssim 10^{9296}$, the explicit bound $2^{21}\operatorname{rad}(n)^8 < n^5$ is strictly tighter and near-optimal at $8{,}589{,}869{,}056$.

## Repository Layout

- [`Challenge.lean`](Challenge.lean) — minimal statement-only surface audited by readers (only Mathlib imports; deliberate `sorry`s).
- [`Solution.lean`](Solution.lean) — connects the three advertised declarations to their completed proofs (`0 sorry`, axioms strictly within `[propext, Quot.sound, Classical.choice]`).
- [`OddPerfectRadical.lean`](OddPerfectRadical.lean) & [`OddPerfectRadical/`](OddPerfectRadical/) — pruned unconditional proof library extracted from [`p-gourseaud/perfect-number`](https://github.com/p-gourseaud/perfect-number) (zero *abc* / RH / external conjecture code).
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
