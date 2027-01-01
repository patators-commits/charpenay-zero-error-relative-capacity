# Zero-Error Product Capacities on Genuinely Confusable Schläfli Channels, Coloring–Haemers Subchannel Collapse, and Quantified Exponential Typical-Code Rate Loss

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25634532.svg)](https://doi.org/10.5281/zenodo.25634532)
[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Unconditional **Lean 4.37.1 + Mathlib v4.37.1** (`0 sorry`, `0 native_decide`) formalization of exact zero-error parallel block capacities on products of genuinely confusable channels and quantified positive-tolerance and constant-composition exponential rate losses for $L_\infty$-typical zero-error codes.

## Main Formalized Theorems (`Challenge.lean` / `Solution.lean`)

1. **`CharpenayZeroError.genuinely_confusable_product_capacities_and_synergy`** — Proves that the $27$-line Schläfli meeting-line graph `S`, the $29$-symbol non-uniform confusable join `G = ConfusableJoin S (CompleteSep 2)`, and the $11$-line closed-neighborhood subchannel `SW11` are all genuinely confusable with identical exact capacity `Exact S 3`, `Exact G 3`, and `Exact SW11 3`, while the skew-line graph `B` satisfies `GenuinelyConfusable B`, `Hit B 6`, and `Upper B 7`. Both `Par S B` and the non-complementary $29 \times 27$ product `Par G B` are themselves genuinely confusable yet achieve `Exact (Par S B) 27` and `Exact (Par G B) 27` across all block lengths ($27 > 3 \cdot 7 = 21$), whereas replacing `S` or `G` by the capacity-$3$ subchannel `SW11` collapses parallel capacity to `Upper (Par SW11 B) 21` ($21 < 27$, strictly improving on the $3 \cdot 9 = 27$ Lovász orthonormal product bound via fiber $3$-coloring combined with $7$-dimensional Haemers fitting).
2. **`CharpenayZeroError.quantified_typical_exponential_rate_loss`** — Proves closed-form positive-tolerance exponential rate loss $|A| \le (9 / (3 + s))^{|I|}$ with $9 / (3 + s) < 3$ ($s = p(\mathrm{inr}\,0) + p(\mathrm{inr}\,1) - 2\delta > 0$) across all nonempty blocks `I` on `G`, sharpening at $s \ge 1$ to $|A| \le 2^{|I|}$ paired with asymptotically tight multi-letter `0`-typical codes achieving $2^{2m} \le |A| (m + 1)^2$ on `Fin 2 × Fin m`; and on `Par S B` (`Exact (Par S B) 27`), proves positive-tolerance rate loss $|A| \le (80/3)^{|I|} < 27^{|I|}$ via tilted Lovász handles (`repSTilt`) whenever $\sum_{v \in N_0} p(v) + 10\delta \le 1/8$ (certified on `p0` at $\delta = 1/80$, paired with the disjoint-support comparison marginal `q0` uniform on `N0`), and $|A| \le 21^{|I|}$ ($21/27 = 7/9$) on `W11`-supported `0`-typical marginals.

## Building and Verifying

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```
