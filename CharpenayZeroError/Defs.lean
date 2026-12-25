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

end CharpenayZeroError
