# Schläfli–Haemers Spectral Algebra, Double-Blowup Synergy, and Kneser Helly Gaps in Zero-Error Relative Capacity

[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Unconditional **Lean 4.37.1 + Mathlib v4.37.1** formalization of the Lorentz 27-line Schläfli/Clebsch pair, field-independent Haemers rank `7`, injective double-blowup embeddings, Kneser hypergraph Helly gaps, and logarithmic synergy certificates ([`10.5281/zenodo.25430009`](https://doi.org/10.5281/zenodo.25430009)).

- **Author:** Aleksei Voskresenskii ([ORCID `0009-0001-8385-9704`](https://orcid.org/0009-0001-8385-9704))
- **Companion Preprint:** [`10.5281/zenodo.25430009`](https://doi.org/10.5281/zenodo.25430009)
- **Toolchain:** `leanprover/lean4:v4.37.1` + `mathlib4` `v4.37.1`
- **Verification Kernels:** `Lean` (`v4.37.1`), `con-ron`, and `NanoDa` via `lake comparator`
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound` (`0` `sorry`s in proof modules, `0` `native_decide`)
- **License:** Apache-2.0

---

## Advertised Theorems (`Challenge.lean` / `Solution.lean`)

1. **`CharpenayZeroError.schlaefli_pair_and_bose_mesner`** — Lorentz `ℤ^7` construction of `(S, B)` on `Fin 27` and `R² = 6R + 5J` (`0 native_decide`).
2. **`CharpenayZeroError.schlaefli_haemers_rank_seven`** — `(Rmat K).rank = 7` over every `Field K`.
3. **`CharpenayZeroError.double_blowup_injective`** — injective double-blowup embedding into join-apart product channels.
4. **`CharpenayZeroError.kneser_helly_gap_and_fractional_rate`** — pairwise blind `k`-subsets on `2k+1` vertices vs. exact transversal `k + 1` and fractional rate `< 1`.
5. **`CharpenayZeroError.schlaefli_synergy_and_R2_certificates`** — exact synergy `L = log₂(9/7) > 0` and strict `R₁ / R₂` gap certificates.

---

## Repository Structure

- `Challenge.lean` — standalone human-auditable statement surface importing only `Mathlib`.
- `Solution.lean` — exports all proved theorems matching `Challenge.lean` and `comparator.json`.
- `CharpenayZeroError/Defs.lean` — shared transparent definitions matching `Challenge.lean` definitionally.
- `CharpenayZeroError/Core.lean` — complete machine-checked proof development (`0 sorry`, `0 native_decide`).
- `CharpenayZeroError.lean` — top-level bridge connecting `CharpenayZeroError/Core.lean` to the `Challenge.lean` surface.
- `comparator.json` — `lake comparator` verification contract.
- `formalization.yaml` — Palomar `v0.4` formalization metadata.

---

## Building and Verifying

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

Submissions to Palomar use [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).
