# Zero-Error Block & Relative Typical Capacity: Tensor Orthonormal Kraft Packing, Biorthogonal Haemers Bounds, the 27-Line Schläfli Graphs, and Strict Typical-Code Sub-Multiplicativity

[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Unconditional **Lean 4.37.1 + Mathlib v4.37.1** (`0 sorry`, `0 native_decide`) formalization of operational zero-error block codes (`Code G x`), Lovász orthonormal tensor Kraft packing (`Rep`), Haemers biorthogonal rank bounds (`Fit`), the 27-line Schläfli cubic-surface graphs (`G0`, `G1`), and `L_∞`-typical zero-error codes (`TypicalCode`).

## Main Formalized Theorems (`Challenge.lean` / `Solution.lean`)

1. **`CharpenayZeroError.orthonormal_kraft_and_biorthogonal_haemers_bounds`** — Proves that every orthonormal representation `Rep G p Y` implies the universal finite-block `Kraft G p` inequality (`∑_a ∏_i p(x_{a,i}) ≤ 1`), is closed under parallel products `Par` and confusable joins `ConfusableJoin`, and yields `Upper G m`, while every biorthogonal fitting `Fit G Y` yields `Upper G |Y|`.
2. **`CharpenayZeroError.schlafli_27_lines_haemers_and_exact_parallel_capacity`** — Constructs the 27-line Schläfli cubic-surface graphs `G0 = B` and `G1 = S` on `X = Fin 27` via the Lorentzian `I_{1,6}` pairing `D`, proving `Upper G0 7`, `Upper G1 8`, `Kraft B (fun _ => 1/9)`, `Kraft S (fun _ => 1/3)`, `Exact S 3`, and `Exact (Par S (CompleteSep 8)) (3 * 8)` (`24 < 27`).
3. **`CharpenayZeroError.operational_typical_code_bounds_and_strict_marginal_obstruction`** — Proves the exponential `L_∞`-typical zero-error code rate bound `|A| ≤ exp(|I| ∑_v (p(v) + δ)(-log w(v)))` across all block lengths `I` and tolerances `δ`, paired with strict constant-composition finite-block sub-multiplicativity `|A| < m^|I|` (and `|A| < 24^|I|` on `Par S (CompleteSep 8)`) for every nontrivial `0`-typical parallel code.

## Building and Verifying

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

Submissions to Palomar use [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).
