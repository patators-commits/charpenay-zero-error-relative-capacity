module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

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

def Apart {V : Type} (G : V → V → Prop) (x y : V) : Prop :=
  x ≠ y ∧ ¬ G x y

def JoinApart {V W : Type} (G : V → V → Prop) : V ⊕ W → V ⊕ W → Prop
  | .inl x, .inl y => Apart G x y
  | .inr x, .inr y => x ≠ y
  | _, _ => False

def fill {V W : Type} (z : V ⊕ W) (a : V) (b : W) : V × W :=
  match z with
  | .inl x => (x, b)
  | .inr y => (a, y)

def Covers {V : Type} (k : ℕ) (T : Finset V) : Prop :=
  ∀ X : Finset V, X.card = k → ∃ i ∈ T, i ∉ X

noncomputable def bits (x : ℝ) : ℝ := Real.log x / Real.log 2
noncomputable def synergyL : ℝ := bits (9 / 7)

end CharpenayZeroError
