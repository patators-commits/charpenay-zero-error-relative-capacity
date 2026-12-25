module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace CharpenayZeroError

/-- Zero-error distinguishability relation on channel input alphabet `V`. -/
abbrev Sep (V : Type) := V → V → Prop

/-- Noiseless `k`-ary channel: every pair of distinct symbols is distinguishable. -/
def CompleteSep (k : ℕ) : Sep (Fin k) := fun i j => i ≠ j

/-- Parallel (OR-product / co-normal) zero-error channel on `V × W`. -/
def Par {V W : Type} (g : Sep V) (h : Sep W) : Sep (V × W) :=
  fun a b => g a.1 b.1 ∨ h a.2 b.2

/-- Confusable join on `V ⊕ W`: cross-component pairs are indistinguishable (`False`). -/
def ConfusableJoin {V W : Type} (g : Sep V) (h : Sep W) : Sep (V ⊕ W)
  | .inl a, .inl b => g a b
  | .inr a, .inr b => h a b
  | _, _ => False

/-- Disjoint sum on `V ⊕ W`: cross-component pairs are distinguishable (`True`). -/
def DisjointChannel {V W : Type} (g : Sep V) (h : Sep W) : Sep (V ⊕ W)
  | .inl a, .inl b => g a b
  | .inr a, .inr b => h a b
  | _, _ => True

/-- Genuine confusability: there exists a distinct pair of indistinguishable inputs. -/
def GenuinelyConfusable {V : Type} (g : Sep V) : Prop := ∃ a b, a ≠ b ∧ ¬g a b

/-- Operational zero-error block code `x : A → I → V` over coordinate block `I`. -/
def Code {V A I : Type} (g : Sep V) (x : A → I → V) : Prop :=
  ∀ a b, a ≠ b → ∃ i, g (x a i) (x b i)

/-- Single-letter zero-error code existence of size `m`. -/
def Hit {V : Type} (g : Sep V) (m : ℕ) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (x : A → Fin 1 → V), Code g x ∧ Fintype.card A = m

/-- Universal exponential block-capacity upper bound `|A| ≤ m^|I|` across all finite blocks `I`. -/
def Upper {V : Type} (g : Sep V) (m : ℕ) : Prop :=
  ∀ (I A : Type) [Fintype I] [Fintype A] (x : A → I → V),
    Code g x → Fintype.card A ≤ m ^ Fintype.card I

/-- Exact all-blocklength zero-error capacity `m`: achieved in 1 letter and valid for all blocks. -/
def Exact {V : Type} (g : Sep V) (m : ℕ) : Prop := Hit g m ∧ Upper g m

/-- Multiplicative tensor Kraft packing inequality `∑_a ∏_i w(x_{a,i}) ≤ 1`. -/
def Kraft {V : Type} (g : Sep V) (w : V → ℚ) : Prop :=
  ∀ (I A : Type) [Fintype I] [Fintype A] (x : A → I → V),
    Code g x → ∑ a, ∏ i, w (x a i) ≤ 1

/-- Empirical symbol frequency `|{i : I | u i = v}| / |I|` of codeword `u`. -/
def EmpFreq {V I : Type} [DecidableEq V] [Fintype I] (u : I → V) (v : V) : ℚ :=
  ((Finset.univ.filter fun i => u i = v).card : ℚ) / Fintype.card I

/-- `L_∞`-typicality `max_v |EmpFreq(u, v) - p(v)| ≤ δ`. -/
def LinfTypical {V I : Type} [DecidableEq V] [Fintype I] (p : V → ℚ) (δ : ℚ) (u : I → V) : Prop :=
  ∀ v, |EmpFreq u v - p v| ≤ δ

/-- Operational `δ`-typical zero-error block code under marginal `p`. -/
def TypicalCode {V A I : Type} [DecidableEq V] [Fintype I] (g : Sep V)
    (p : V → ℚ) (δ : ℚ) (x : A → I → V) : Prop :=
  Code g x ∧ ∀ a, LinfTypical p δ (x a)

/-- The 27-vertex alphabet of lines on a smooth cubic surface (Schläfli configuration). -/
abbrev X := Fin 27

/-- Enumeration of the 15 unordered pairs in `{0,..,5}` indexing the exceptional lines `F_{ij}`. -/
def pair6 : ℕ → ℕ × ℕ
  | 0 => (0,1) | 1 => (0,2) | 2 => (0,3) | 3 => (0,4) | 4 => (0,5)
  | 5 => (1,2) | 6 => (1,3) | 7 => (1,4) | 8 => (1,5)
  | 9 => (2,3) | 10 => (2,4) | 11 => (2,5)
  | 12 => (3,4) | 13 => (3,5) | _ => (4,5)

/-- Lorentzian `I_{1,6}` divisor coordinates in `Pic(S) ≅ ℤ^{1,6}` of the 27 lines. -/
def D (v : X) (k : Fin 7) : ℤ :=
  if v.val < 6 then if k.val = v.val + 1 then 1 else 0
  else if v.val < 12 then
    if k.val = 0 then 2 else if k.val = v.val - 5 then 0 else -1
  else
    let p := pair6 (v.val - 12)
    if k.val = 0 then 1 else if k.val = p.1 + 1 ∨ k.val = p.2 + 1 then -1 else 0

/-- Lorentzian `I_{1,6}` intersection pairing (`-1` self, `1` meeting lines, `0` skew lines). -/
def L_int (u v : X) : ℤ :=
  D u 0 * D v 0 - (D u 1 * D v 1 + D u 2 * D v 2 + D u 3 * D v 3 +
    D u 4 * D v 4 + D u 5 * D v 5 + D u 6 * D v 6)

/-- Schläfli meeting-line distinguishability graph (`10`-regular on `27` vertices). -/
abbrev S : Sep X := fun u v => L_int u v = 1

/-- Complementary Schläfli skew-line distinguishability graph (`16`-regular on `27` vertices). -/
abbrev B : Sep X := fun u v => u ≠ v ∧ L_int u v = 0

/-- `29`-symbol confusable-join alphabet `X ⊕ Fin 2`. -/
abbrev J := X ⊕ Fin 2

/-- Non-uniform confusable-join channel `ConfusableJoin S (CompleteSep 2)` of capacity `3`. -/
def G : Sep J := ConfusableJoin S (CompleteSep 2)

/-- Closed `11`-line neighborhood `{0} ∪ N_S(0)` on the cubic surface. -/
abbrev W11 (v : X) : Prop := v = 0 ∨ S 0 v

/-- Induced `11`-symbol meeting-line subchannel on `W11` (retaining exact capacity `3`). -/
abbrev SW11 : Sep {v : X // W11 v} := fun u v => S u.1 v.1

/-- Open `10`-line `S`-neighborhood `N_S(0) ⊆ X`. -/
def N0 : Finset X := Finset.univ.filter (S 0)

/-- Right-supported uniform binary marginal on `J = X ⊕ Fin 2`. -/
def binaryP : J → ℚ := Sum.elim (fun _ => 0) (fun _ => 1 / 2)

/-- Marginal supported off `N_S(0)` (`17` lines `{0} ∪ N_B(0)`). -/
def p0 (v : X) : ℚ := if S 0 v then 0 else 1 / 17

/-- Disjoint-support marginal uniform on `N_S(0)` (`10` lines meeting line `0`). -/
def q0 (v : X) : ℚ := if S 0 v then 1 / 10 else 0

/-- **Sharp Zero-Error Capacities, Non-Complementary Synergy & Coloring–Haemers Subchannel Collapse on Products of Genuinely Confusable Graphs**:
(1) the meeting-line graph `S` (`27` symbols), the non-uniform confusable join `G = ConfusableJoin S (CompleteSep 2)`
(`29` symbols), the `11`-line closed-neighborhood subchannel `SW11`, and the skew-line graph `B` (`27` symbols)
are all genuinely confusable, with `Exact S 3`, `Exact G 3`, `Exact SW11 3`, `Hit B 6`, and `Upper B 7`;
(2) both the complementary product `Par S B` and the non-complementary `29 × 27` product `Par G B`
are themselves genuinely confusable, yet achieve exact all-blocklength zero-error capacity
`Exact (Par S B) 27` and `Exact (Par G B) 27`, strictly exceeding `(3 * 7)^|I| = 21^|I|` (`3 * 7 < 27`); while
(3) replacing `S` or `G` by the capacity-`3` subchannel `SW11` collapses parallel capacity from `27^|I|`
down to `Upper (Par SW11 B) 21` (`21 < 27`, strictly improving on the `3 * 9 = 27` Lovász orthonormal
product bound via fiber `3`-coloring combined with `7`-dimensional Haemers rank). -/
theorem genuinely_confusable_product_capacities_and_synergy :
    GenuinelyConfusable S ∧ GenuinelyConfusable B ∧
    Exact S 3 ∧ Hit B 6 ∧ Upper B 7 ∧ Exact (Par S B) 27 ∧
    GenuinelyConfusable G ∧ GenuinelyConfusable SW11 ∧
    GenuinelyConfusable (Par S B) ∧ GenuinelyConfusable (Par G B) ∧
    Exact G 3 ∧ Exact SW11 3 ∧ Exact (Par G B) 27 ∧ Upper (Par SW11 B) 21 ∧
    3 * 7 < 27 := by
  sorry

/-- **Quantified Positive-Tolerance & Constant-Composition Exponential Rate Loss with Matching Multi-Letter Achievability**:
(1) on `G = ConfusableJoin S (CompleteSep 2)` (`Exact G 3`), every marginal `p`, tolerance `δ`,
and `δ`-typical zero-error code `TypicalCode G p δ x` with positive right-component weight
`s = p(.inr 0) + p(.inr 1) - 2δ > 0` satisfies the closed-form exponential upper bound
`|A| ≤ (9 / (3 + s))^|I|` with `9 / (3 + s) < 3` across all nonempty blocks `I`, sharpening at
`s ≥ 1` to `|A| ≤ 2^|I|`;
(2) multi-letter `0`-typical codes over `Fin 2 × Fin m` match the `s = 1` endpoint base `2` up to
the polynomial type factor `(m + 1)^2`: `2^(2m) ≤ |A| (m + 1)^2`; and
(3) on `Par S B` (`Exact (Par S B) 27`), tilted Lovász handle packing (`repSTilt`) combined with
`9`-coloring of `B` proves positive-tolerance exponential rate loss `|A| ≤ (80 / 3)^|I|` (`80 / 3 < 27`)
whenever `∑_{v ∈ N0} p(v) + 10δ ≤ 1/8` (certified on `p0` at positive tolerance `δ = 1/80`, paired
with the disjoint-support comparison marginal `q0` uniform on `N0`), while `W11`-supported `0`-typical
first marginals suffer the
Haemers–coloring exponential rate drop `|A| ≤ 21^|I|` (`21 / 27 = 7 / 9 < 1`). -/
theorem quantified_typical_exponential_rate_loss :
    (∀ (I A : Type) [Fintype I] [Fintype A] [Nonempty I] (p : J → ℚ) (δ : ℚ) (x : A → I → J),
      TypicalCode G p δ x → 0 < p (.inr 0) + p (.inr 1) - 2 * δ →
      (Fintype.card A : ℚ) ≤
        (9 / (3 + (p (.inr 0) + p (.inr 1) - 2 * δ))) ^ Fintype.card I ∧
      9 / (3 + (p (.inr 0) + p (.inr 1) - 2 * δ)) < 3) ∧
    (∀ (I A : Type) [Fintype I] [Fintype A] (p : J → ℚ) (δ : ℚ) (x : A → I → J),
      TypicalCode G p δ x → 1 ≤ p (.inr 0) + p (.inr 1) - 2 * δ →
      Fintype.card A ≤ 2 ^ Fintype.card I) ∧
    (∀ m : ℕ, 0 < m → ∃ (A : Type) (_ : Fintype A) (x : A → (Fin 2 × Fin m) → J),
      TypicalCode G binaryP 0 x ∧ 2 ^ (2 * m) ≤ Fintype.card A * (m + 1) ^ 2) ∧
    (∀ (I A : Type) [Fintype I] [Fintype A] [Nonempty I] (p : X → ℚ) (δ : ℚ) (x : A → I → X × X),
      Code (Par S B) x → (∀ a, LinfTypical p δ (fun i => (x a i).1)) →
      ∑ v ∈ N0, p v + 10 * δ ≤ 1 / 8 →
      (Fintype.card A : ℚ) ≤ (80 / 3 : ℚ) ^ Fintype.card I) ∧
    ((80 / 3 : ℚ) < 27 ∧ ∑ v, p0 v = 1 ∧ ∑ v, q0 v = 1 ∧
      (∀ v, min (p0 v) (q0 v) = 0) ∧ ∑ v ∈ N0, p0 v + 10 * (1 / 80 : ℚ) ≤ 1 / 8) ∧
    ((21 : ℚ) / 27 = 7 / 9 ∧ 21 < 27) ∧
    (∀ (I A : Type) [Fintype I] [Fintype A] [Nonempty I] (p : X → ℚ) (x : A → I → X × X),
      Code (Par S B) x → (∀ a, LinfTypical p 0 (fun i => (x a i).1)) →
      (∀ v, ¬W11 v → p v = 0) → Fintype.card A ≤ 21 ^ Fintype.card I) := by
  sorry

end CharpenayZeroError
