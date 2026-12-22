module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.Bounds.Basic

@[expose] public section

namespace CharpenayZeroError

open scoped BigOperators

abbrev X := Fin 27
abbrev F := Fin 7

def coord : X → F → ℤ :=
  ![
    ![0,-1, 0, 0, 0, 0, 0],
    ![0, 0,-1, 0, 0, 0, 0],
    ![0, 0, 0,-1, 0, 0, 0],
    ![0, 0, 0, 0,-1, 0, 0],
    ![0, 0, 0, 0, 0,-1, 0],
    ![0, 0, 0, 0, 0, 0,-1],
    ![1, 1, 1, 0, 0, 0, 0],
    ![1, 1, 0, 1, 0, 0, 0],
    ![1, 1, 0, 0, 1, 0, 0],
    ![1, 1, 0, 0, 0, 1, 0],
    ![1, 1, 0, 0, 0, 0, 1],
    ![1, 0, 1, 1, 0, 0, 0],
    ![1, 0, 1, 0, 1, 0, 0],
    ![1, 0, 1, 0, 0, 1, 0],
    ![1, 0, 1, 0, 0, 0, 1],
    ![1, 0, 0, 1, 1, 0, 0],
    ![1, 0, 0, 1, 0, 1, 0],
    ![1, 0, 0, 1, 0, 0, 1],
    ![1, 0, 0, 0, 1, 1, 0],
    ![1, 0, 0, 0, 1, 0, 1],
    ![1, 0, 0, 0, 0, 1, 1],
    ![2, 0, 1, 1, 1, 1, 1],
    ![2, 1, 0, 1, 1, 1, 1],
    ![2, 1, 1, 0, 1, 1, 1],
    ![2, 1, 1, 1, 0, 1, 1],
    ![2, 1, 1, 1, 1, 0, 1],
    ![2, 1, 1, 1, 1, 1, 0]
  ]

def lorentz (u v : F → ℤ) : ℤ :=
  -(u 0 * v 0) + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 + u 4 * v 4 + u 5 * v 5 + u 6 * v 6

def R (x y : X) : ℤ := lorentz (coord x) (coord y)
def B (x y : X) : Prop := R x y = -1
def S (x y : X) : Prop := R x y = 0

def Rmat (K : Type) [Field K] : Matrix X X K :=
  Matrix.of fun x y => (R x y : K)

/-- Reflexive symbol confusability on a zero-error channel with confusion graph `G`. -/
def Conf {V : Type} (G : V → V → Prop) (x y : V) : Prop :=
  x = y ∨ G x y

/-- One-shot zero-error symbol distinguishability (`x ≠ y` and `x, y` share no receiver output). -/
def Apart {V : Type} (G : V → V → Prop) (x y : V) : Prop :=
  x ≠ y ∧ ¬ G x y

/-- Shannon strong product of confusion graphs, modeling parallel use of channels `G` and `H`. -/
def Strong {V W : Type} (G : V → V → Prop) (H : W → W → Prop) : (V × W) → (V × W) → Prop :=
  fun x y => x ≠ y ∧ Conf G x.1 y.1 ∧ Conf H x.2 y.2

/-- Product channel pairing confusable alphabet `(V, G)` with noiseless side alphabet `W`. -/
def ProductJoinChannel {V W : Type} (G : V → V → Prop) : (V × W) → (V × W) → Prop :=
  Strong G (fun _ _ => False)

/-- `n`-shot zero-error blockword distinguishability across `n` channel uses. -/
def WordApart {V : Type} {n : ℕ} (G : V → V → Prop) (u v : Fin n → V) : Prop :=
  ∃ t : Fin n, Apart G (u t) (v t)

/-- Zero-error block code of size `m` and blocklength `n` for confusion graph `G`. -/
def IsZeroErrorCode {V : Type} {m n : ℕ} (G : V → V → Prop) (C : Fin m → (Fin n → V)) : Prop :=
  ∀ i j : Fin m, i ≠ j → WordApart G (C i) (C j)

def JoinApart {V W : Type} (G : V → V → Prop) : V ⊕ W → V ⊕ W → Prop
  | .inl x, .inl y => Apart G x y
  | .inr x, .inr y => x ≠ y
  | _, _ => False

def fill {V W : Type} (z : V ⊕ W) (a : V) (b : W) : V × W :=
  match z with
  | .inl x => (x, b)
  | .inr y => (a, y)

/-- A subset `T ⊆ V` zero-error resolves the size-`k` erasure/ambiguity hypergraph channel if every
`k`-element ambiguity event `A ⊆ V` leaves at least one unconfused symbol `i ∈ T \ A`. -/
def Covers {V : Type} (k : ℕ) (T : Finset V) : Prop :=
  ∀ A : Finset V, A.card = k → ∃ i ∈ T, i ∉ A

/-- A fractional zero-error list-channel packing on `V` assigns nonnegative symbol weights `p`
whose total weight on every `(k + 1)`-symbol receiver confusion list `Y` is at most `1`. -/
def FractionalListPacking {V : Type} [Fintype V] (k : ℕ) (p : V → ℝ) : Prop :=
  (∀ v : V, 0 ≤ p v) ∧ ∀ Y : Finset V, Y.card = k + 1 → ∑ v ∈ Y, p v ≤ 1

def Peak {T : Type} (f : T → ℝ) (x : T) : Prop := ∀ y, f y ≤ f x
def Peaks {T : Type} (f : T → ℝ) : Set T := {x | Peak f x}

def Envelope {T : Type} (f mass : T → ℝ) (a b : ℝ) : Prop :=
  ∀ x, f x ≤ mass x * a + (1 - mass x) * b

noncomputable def bits (x : ℝ) : ℝ := Real.log x / Real.log 2
noncomputable def synergyL : ℝ := bits (9 / 7)

end CharpenayZeroError
