module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

noncomputable section
open scoped Classical BigOperators
open Finset

namespace CharpenayZeroError

/-!
# Zero-Error Block & Relative Typical Capacity: Tensor Orthonormal Kraft Packing, Biorthogonal Haemers Rank Bounds, the 27-Line Schläfli Graphs, and Strict Typical-Code Sub-Multiplicativity

Standalone operational formalization of zero-error block codes (`Code G x`) and `L_∞`-typical
zero-error codes (`TypicalCode G H p q δ x`):
1. General orthonormal Lovász representation (`Rep`) → multiplicative tensor `Kraft` inequality
   across arbitrary finite block lengths `I`, closed under parallel product `Par` (`tensorW`) and
   confusable join `ConfusableJoin` (`mix`), plus biorthogonal Haemers fitting (`Fit`) → universal
   block-capacity bound `Upper G (Fintype.card Y)`;
2. Explicit 27-line Schläfli cubic-surface construction (`X = Fin 27`, `G0 = B`, `G1 = S` via the
   Lorentzian `I_{1,6}` intersection pairing `D`): proves `Upper G0 7` (7-dimensional Haemers fit),
   `Upper G1 8` (8-dimensional shifted Haemers fit), `Exact S 3` (via explicit 28-dimensional
   association-scheme Gram representation `repS` and 3-line triangle witness), and exact parallel
   capacity `Exact (Par S (CompleteSep 8)) (3 * 8)` (`24 < 27 = |X|`);
3. Operational `L_∞`-typical zero-error code bounds: general exponential Kraft-typical rate bound
   `|A| ≤ exp(|I| ∑_v (p(v) + δ)(-log w(v)))` for all `δ`-typical zero-error block codes, paired
   with strict constant-composition finite-block sub-multiplicativity `|A| < m^|I|` (and
   `|A| < 24^|I|` on `Par S (CompleteSep 8)`) for every nontrivial `0`-typical parallel code.
-/

/-- Zero-error distinguishability relation on channel input alphabet `V` (distinct inputs `x, y`
are zero-error distinguishable iff `G x y`). -/
abbrev Sep (V : Type) := V → V → Prop

variable {V W Y Z I A : Type}

/-- Noiseless `m`-ary channel: every pair of distinct letters is zero-error distinguishable. -/
def CompleteSep (m : ℕ) : Sep (Fin m) := fun x y => x ≠ y

/-- Confusable join of two channels: cross-component pairs cannot be distinguished (`False`). -/
def ConfusableJoin (G : Sep V) (H : Sep W) : Sep (V ⊕ W)
  | .inl x, .inl y => G x y
  | .inr x, .inr y => H x y
  | _, _ => False

/-- Disjoint sum of two channels: cross-component pairs are always distinguishable (`True`). -/
def DisjointChannel (G : Sep V) (H : Sep W) : Sep (V ⊕ W)
  | .inl x, .inl y => G x y
  | .inr x, .inr y => H x y
  | _, _ => True

/-- Parallel (OR-product / co-normal) zero-error channel: two pairs are distinguishable iff either
coordinate is distinguishable. -/
def Par (G : Sep V) (H : Sep W) : Sep (V × W) :=
  fun x y => G x.1 y.1 ∨ H x.2 y.2

/-- Zero-error block code `x : A → I → V` over index block `I`: every distinct pair of messages
is distinguishable in at least one coordinate `i : I`. -/
def Code (G : Sep V) (x : A → I → V) : Prop :=
  ∀ a b, a ≠ b → ∃ i, G (x a i) (x b i)

/-- Single-letter zero-error clique / distinguishability witness of size `m`. -/
def Hit (G : Sep V) (m : ℕ) : Prop :=
  ∃ x : Fin m → V, ∀ a b, a ≠ b → G (x a) (x b)

/-- Universal exponential block-capacity upper bound `|A| ≤ m^|I|` across all finite block lengths `I`. -/
def Upper (G : Sep V) (m : ℕ) : Prop :=
  ∀ (I A : Type) [Fintype I] [Fintype A] (x : A → I → V),
    Code G x → Fintype.card A ≤ m ^ Fintype.card I

/-- Exact zero-error capacity value `m`: achieved in 1 letter (`Hit G m`) and universally upper-bounded
across all block lengths (`Upper G m`). -/
def Exact (G : Sep V) (m : ℕ) : Prop := Hit G m ∧ Upper G m

/-- Multiplicative tensor Kraft packing inequality `∑_a ∏_i w(x_{a,i}) ≤ 1` for all zero-error block codes. -/
def Kraft (G : Sep V) (w : V → ℝ) : Prop :=
  ∀ (I A : Type) [Fintype I] [Fintype A] (x : A → I → V),
    Code G x → (∑ a, ∏ i, w (x a i)) ≤ 1

/-- Uniform weight `1 / m` on `V`. -/
def flat (m : ℕ) {V : Type} : V → ℝ := fun _ => (m : ℝ)⁻¹
/-- Sum-alphabet weight `Sum.elim p q`. -/
def mix (p : V → ℝ) (q : W → ℝ) : V ⊕ W → ℝ := Sum.elim p q
/-- Product-alphabet tensor weight `(x, y) ↦ p x * q y`. -/
def tensorW (p : V → ℝ) (q : W → ℝ) : V × W → ℝ :=
  fun z => p z.1 * q z.2

/-- Euclidean inner product `∑_j u_j v_j` over finite coordinate space `Y`. -/
def dot [Fintype Y] (u v : Y → ℝ) : ℝ := ∑ j, u j * v j

/-- Orthonormal Lovász representation of distinguishability graph `G` with vertex weights `w`
in finite-dimensional space `Y → ℝ`. -/
structure Rep (G : Sep V) (w : V → ℝ) (Y : Type) [Fintype Y] where
  h : Y → ℝ
  v : V → Y → ℝ
  hh : dot h h = 1
  vh : ∀ x, dot (v x) h = w x
  vv : ∀ x, dot (v x) (v x) = w x
  orth : ∀ x y, G x y → dot (v x) (v y) = 0

/-- Biorthogonal Haemers fitting representation of distinguishability graph `G` in `Y → ℝ`. -/
structure Fit (G : Sep V) (Y : Type) [Fintype Y] where
  l : V → Y → ℝ
  r : V → Y → ℝ
  diag : ∀ x, dot (l x) (r x) = 1
  orth : ∀ x y, G x y → dot (l x) (r y) = 0

/-- The 27-vertex alphabet of the lines on a smooth cubic surface (Schläfli configuration). -/
abbrev X := Fin 27

/-- Bitmask encoding the 27 exceptional classes `E_1..E_6`, `F_{ij}`, `G_1..G_6` in `Pic(S)` (`I_{1,6}`). -/
def mask (i : ℕ) : ℕ :=
  ([1, 2, 4, 8, 16, 32, 3, 5, 9, 17, 33, 6, 10, 18, 34,
    12, 20, 36, 24, 40, 48, 62, 61, 59, 55, 47, 31] : List ℕ).getD i 0

/-- Right Lorentzian `I_{1,6}` coordinate vector in `ℤ^7` of line `i` on the cubic surface. -/
def line (i j : ℕ) : ℤ :=
  if j = 0 then (if i < 6 then 0 else if i < 21 then 1 else 2)
  else if mask i / 2 ^ (j - 1) % 2 = 1 then
    (if i < 6 then 1 else -1) else 0

/-- Left Lorentzian `I_{1,6}` signature-flipped vector `(-v_0, v_1, ..., v_6)`. -/
def leftLine (i j : ℕ) : ℤ := if j = 0 then -line i j else line i j

/-- Deterministic integer finite sum `∑_{k < n} f k`. -/
def zs : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | n + 1, f => zs n f + f n

/-- Intersection pairing `D(i, j) ∈ {1, 0, -1}` of the 27 lines in `Pic(S)` (`1` on diagonal, `0` skew, `-1` meeting). -/
def D (i j : ℕ) : ℤ := zs 7 fun k => leftLine i k * line j k

/-- Schläfli skew-line distinguishability graph `B` (`D i j = 0`). -/
def B (i j : X) : Prop := D i j = 0
/-- Complementary Schläfli meeting-line distinguishability graph `S` (`D i j = -1`). -/
def S (i j : X) : Prop := D i j = -1

/-- `G0`: skew lines on the cubic surface are distinguishable (`B`). -/
abbrev G0 : Sep X := B
/-- `G1`: intersecting lines on the cubic surface are distinguishable (`S`). -/
abbrev G1 : Sep X := S

/-- Exact marginal empirical-type equivalence across messages `a, b : A`. -/
def SameType [Fintype I] (x : A → I → V) : Prop :=
  ∀ a b : A, ∀ v : V,
    (Finset.univ.filter fun i => x a i = v).card =
    (Finset.univ.filter fun i => x b i = v).card

/-- Symbol occurrence count `|{i : I | x i = v}|` in codeword `x`. -/
def occ [Fintype I] (x : I → V) (v : V) : ℕ :=
  (Finset.univ.filter fun i => x i = v).card

/-- Empirical letter frequency `occ(x, v) / |I|`. -/
def empFreq [Fintype I] (x : I → V) (v : V) : ℝ :=
  (occ x v : ℝ) / Fintype.card I

/-- `L_∞`-typicality predicate `max_v |empFreq(x, v) - p(v)| ≤ δ`. -/
def LinfTypical [Fintype I] (p : V → ℝ) (δ : ℝ) (x : I → V) : Prop :=
  ∀ v, |empFreq x v - p v| ≤ δ

/-- Jointly `δ`-typical zero-error code over parallel channel `Par G H` with marginals `(p, q)`. -/
def TypicalCode [Fintype I] (G : Sep V) (H : Sep W) (p : V → ℝ)
    (q : W → ℝ) (δ : ℝ) (x : A → I → V × W) : Prop :=
  Code (Par G H) x ∧ ∀ a, LinfTypical p δ (fun i => (x a i).1) ∧
    LinfTypical q δ (fun i => (x a i).2)

/-- **Tensor Orthonormal Kraft Packing & Biorthogonal Haemers Block-Capacity Framework**:
(1) every orthonormal representation `Rep G p Y` induces the universal block-length `Kraft G p`
inequality (`∑_a ∏_i p(x_{a,i}) ≤ 1`), is closed under parallel tensor products `Par G H` (`tensorW p q`)
and confusable joins `ConfusableJoin G H` (`mix p q`), and implies `Upper G m` whenever `1 ≤ m · p(v)`; and
(2) every biorthogonal fitting `Fit G Y` forces linear independence of tensor codewords and hence
universal exponential block-capacity bound `Upper G (Fintype.card Y)`. -/
theorem orthonormal_kraft_and_biorthogonal_haemers_bounds :
    (∀ {V Y : Type} [Fintype Y] {G : Sep V} {p : V → ℝ},
      Nonempty (Rep G p Y) → Kraft G p) ∧
    (∀ {V W Y Z : Type} [Fintype Y] [Fintype Z] {G : Sep V} {H : Sep W} {p : V → ℝ} {q : W → ℝ},
      Nonempty (Rep G p Y) → Nonempty (Rep H q Z) →
      Nonempty (Rep (Par G H) (tensorW p q) (Y × Z)) ∧
      Nonempty (Rep (ConfusableJoin G H) (mix p q) (Y × Z))) ∧
    (∀ {V : Type} {G : Sep V} {p : V → ℝ} {m : ℕ},
      Kraft G p → (∀ v, 1 ≤ (m : ℝ) * p v) → Upper G m) ∧
    (∀ {V Y : Type} [Fintype Y] {G : Sep V},
      Nonempty (Fit G Y) → Upper G (Fintype.card Y)) := by
  sorry

/-- **Exact Capacities & Haemers/Lovász Separation on the 27-Line Schläfli Cubic-Surface Graphs**:
on the 27-line Schläfli alphabet `X = Fin 27` with Lorentzian `I_{1,6}` intersection pairing `D`:
(1) `D` satisfies `(i = j → D i j = 1)`, `(i ≠ j → D i j = 0 ∨ D i j = -1)`, and `D i j = D j i`;
(2) biorthogonal Haemers fittings yield `Upper G0 7` (skew lines) and `Upper G1 8` (meeting lines),
while orthonormal association-scheme Gram representations yield `Kraft B (fun _ => 1/9)` and
`Kraft S (fun _ => 1/3)`; and
(3) `Exact S 3`, `Exact (CompleteSep 8) 8`, and `Exact (Par S (CompleteSep 8)) (3 * 8)` hold across
all finite block lengths, with `3 * 8 < Fintype.card X` (`24 < 27`). -/
theorem schlafli_27_lines_haemers_and_exact_parallel_capacity :
    (∀ i j : X, (i = j → D i j = 1) ∧ (i ≠ j → D i j = 0 ∨ D i j = -1) ∧ D i j = D j i) ∧
    Upper G0 7 ∧
    Upper G1 8 ∧
    Kraft B (fun _ => (1 / 9 : ℝ)) ∧
    Kraft S (fun _ => (1 / 3 : ℝ)) ∧
    Exact S 3 ∧
    Exact (CompleteSep 8) 8 ∧
    Exact (Par S (CompleteSep 8)) (3 * 8) ∧
    3 * 8 < Fintype.card X := by
  sorry

/-- **Operational `L_∞`-Typical Zero-Error Code Rate Bound & Strict Constant-Composition Sub-Multiplicativity**:
(1) for every finite alphabet `V`, weight `0 < w(v) ≤ 1` satisfying `Kraft G w`, marginal `p : V → ℝ`,
tolerance `δ : ℝ`, and `δ`-typical zero-error block code `x : A → I → V`,
`|A| ≤ exp(|I| ∑_v (p(v) + δ)(-log w(v)))` (instantiating on `S` with `w ≡ 1/3`); and
(2) for every symmetric channel pair `(G, H)` satisfying `Upper (Par G H) m` and every nontrivial
(`∃ a ≠ b`) exact marginal-type code `TypicalCode G H p q 0 x`, strict sub-multiplicativity
`|A| < m ^ |I|` holds (in particular `|A| < (3 * 8) ^ |I|` for every nontrivial `0`-typical code on
`Par S (CompleteSep 8)`). -/
theorem operational_typical_code_bounds_and_strict_marginal_obstruction :
    (∀ {V I A : Type} [Fintype V] [Fintype I] [Fintype A]
      {G : Sep V} {w p : V → ℝ} {δ : ℝ} {x : A → I → V},
      Kraft G w → (∀ v, 0 < w v) → (∀ v, w v ≤ 1) →
      Code G x → (∀ a, LinfTypical p δ (x a)) →
      (Fintype.card A : ℝ) ≤
        Real.exp (Fintype.card I * ∑ v, (p v + δ) * -Real.log (w v))) ∧
    (∀ {I A : Type} [Fintype I] [Fintype A]
      {p : X → ℝ} {δ : ℝ} {x : A → I → X},
      Code S x → (∀ a, LinfTypical p δ (x a)) →
      (Fintype.card A : ℝ) ≤
        Real.exp (Fintype.card I * ∑ v : X, (p v + δ) * -Real.log ((1 / 3 : ℝ)))) ∧
    (∀ {V W I A : Type} [Fintype I] [Fintype A]
      {G : Sep V} {H : Sep W} {p : V → ℝ} {q : W → ℝ} {m : ℕ}
      {x : A → I → V × W},
      Upper (Par G H) m →
      (∀ u v, G u v → G v u) → (∀ u v, H u v → H v u) →
      TypicalCode G H p q 0 x →
      ∀ a b : A, a ≠ b → Fintype.card A < m ^ Fintype.card I) ∧
    (∀ {I A : Type} [Fintype I] [Fintype A]
      {p : X → ℝ} {q : Fin 8 → ℝ} {x : A → I → X × Fin 8},
      TypicalCode S (CompleteSep 8) p q 0 x →
      ∀ a b : A, a ≠ b → Fintype.card A < (3 * 8) ^ Fintype.card I) := by
  sorry

end CharpenayZeroError

end
