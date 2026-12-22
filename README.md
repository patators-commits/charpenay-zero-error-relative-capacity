# Schläfli–Haemers All-Blocklength Zero-Error Capacity Separation, Double-Blowup Product Codes, and Kneser Fractional List-Capacity Gaps

[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Unconditional **Lean 4.37.1 + Mathlib v4.37.1** formalization of all-blocklength Shannon zero-error block-code capacity bounds on the 27-vertex Schläfli/Clebsch pair (`α(B) = 6`, `C₀(S) = log₂ 3`, `C₀(B) ≤ log₂ 7`, `C₀(S ☒ B) ≥ log₂ 27`, super-additive block-rate gap `≥ log₂(9/7)` for every `n ≥ 1`), double-blowup zero-error product-channel codes, `62`/`63`-vertex relative-rate non-reconstruction and `74`-vertex all-blocklength weighted rate gaps addressing Open Questions 1 & 2 of Charpenay, Le Treust, and Roumy (*IEEE Trans. Inf. Theory* 2026; companion preprint [`10.5281/zenodo.25430009`](https://doi.org/10.5281/zenodo.25430009)), and exact fractional zero-error list-channel capacity `log₂((2k + 1)/(k + 1))` on Kneser hypergraphs.

- **Author:** Aleksei Voskresenskii ([ORCID `0009-0001-8385-9704`](https://orcid.org/0009-0001-8385-9704))
- **Companion Preprint:** [`10.5281/zenodo.25430009`](https://doi.org/10.5281/zenodo.25430009)
- **Toolchain:** `leanprover/lean4:v4.37.1` + `mathlib4` `v4.37.1`
- **Verification Kernels:** `Lean` (`v4.37.1`), `con-ron`, and `NanoDa` via `lake comparator`
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound` (`0` `sorry`s in proof modules, `0` `native_decide`)
- **License:** Apache-2.0

---

## Advertised Theorems (`Challenge.lean` / `Solution.lean`)

1. **`CharpenayZeroError.schlaefli_haemers_all_blocklength_capacity_separation`** — field-independent rank `7` of `Rmat K`, exact 1-shot capacity `α(B) = 6`, exact `n`-shot capacity `3^n` on `S` via tensored symmetric-idempotent Gram–Bessel certificates, Haemers tensor-rank upper bound `≤ 7^n` on `B`, explicit `27^n` zero-error codes on `Strong S B`, and per-channel super-additive rate gap `≥ log₂(9/7)` for every `n ≥ 1`.
2. **`CharpenayZeroError.double_blowup_product_channel_zero_error_code`** — pairwise `WordApart (ProductJoinChannel G)` zero-error distinguishability and additive block rate `(log₂ M₀ + log₂ M₁ + log₂ M₂) / n` for double-blowup codes of size `M₀ * M₁ * M₂`.
3. **`CharpenayZeroError.charpenay_relative_capacity_and_74_vertex_gap`** — `62`-vertex disjoint coupling maximizers under identical marginal input support, `63`-vertex injective non-factor-optimal continuum of maximizers, and `74`-vertex all-blocklength `(γ, 1 - γ)`-weighted zero-error block-rate gap `≥ γ log₂(9/7) > γ² log₂(9/7) > 0` (plus the connected `R₂` skew gap).
4. **`CharpenayZeroError.kneser_hypergraph_list_vs_pairwise_zero_error_gap`** — pairwise intersections of `(k + 1)`-lists on `2k + 1` symbols, exact minimum zero-error resolving subalphabet `k + 1`, and exact maximum fractional list-channel rate `IsGreatest = log₂((2k + 1)/(k + 1)) ∈ (0, 1)`.

---

## Repository Structure

- `Challenge.lean` — standalone human-auditable statement surface importing only `Mathlib`.
- `Solution.lean` — exports all proved theorems matching `Challenge.lean` and `comparator.json`.
- `CharpenayZeroError/Defs.lean` — shared transparent channel and zero-error code definitions matching `Challenge.lean` definitionally.
- `CharpenayZeroError/Core.lean` — complete machine-checked proof development (`0 sorry`, `0 native_decide`).
- `CharpenayZeroError.lean` — top-level all-blocklength capacity, double-blowup, and Kneser list-packing proofs exporting the `Challenge.lean` surface.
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
