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

end CharpenayZeroError

end
