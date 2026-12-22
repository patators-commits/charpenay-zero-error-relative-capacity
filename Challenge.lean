module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-!
# Schläfli–Haemers Spectral Algebra, Double-Blowup Synergy, and Kneser Helly Gaps in Zero-Error Relative Capacity

Standalone statement surface formalizing the algebraic, spectral, combinatorial, and hypergraph
constructions underlying the `62`-, `63`-, and `74`-vertex solutions to Open Questions 1 & 2 of
Charpenay, Le Treust, and Roumy (*IEEE Trans. Inf. Theory* 2026; companion preprint
`doi:10.5281/zenodo.25430009`).
-/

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


/-- Explicit 27-line Lorentz construction in `ℤ^7` yielding complementary irreflexive symmetric
Schläfli/Clebsch graphs `(S, B)` on `Fin 27` whose signed kernel `R` satisfies `R² = 6R + 5J`. -/
theorem schlaefli_pair_and_bose_mesner :
    (∀ x : X, ¬ S x x ∧ ¬ B x x) ∧
    (∀ x y : X, (S x y ↔ S y x) ∧ (B x y ↔ B y x)) ∧
    (∀ x y : X, x ≠ y → (S x y ↔ ¬ B x y)) ∧
    (∀ x y : X, (∑ z : X, R x z * R z y) = 6 * R x y + 5) := by
  sorry

/-- Exact Haemers matrix rank `(Rmat K).rank = 7` over **every** field `K`. -/
theorem schlaefli_haemers_rank_seven (K : Type) [Field K] :
    (Rmat K).rank = 7 := by
  sorry

/-- Injective double-blowup codeword construction into join-apart product channels. -/
theorem double_blowup_injective {I A D T V W : Type}
    (G : V → V → Prop) (word : I → T → V ⊕ W)
    (fa : I → A → T → V) (fb : I → D → T → W)
    (sep : ∀ i j, i ≠ j → ∃ t, JoinApart G (word i t) (word j t))
    (recoverA : ∀ i a a', a ≠ a' → ∃ t y, word i t = Sum.inr y ∧ fa i a t ≠ fa i a' t)
    (recoverB : ∀ i b b', b ≠ b' → ∃ t x, word i t = Sum.inl x ∧ fb i b t ≠ fb i b' t) :
    Function.Injective
      (fun p : I × A × D => fun t => fill (word p.1 t) (fa p.1 p.2.1 t) (fb p.1 p.2.2 t)) := by
  sorry

/-- Kneser hypergraph Helly gap: on `|V| = 2k + 1`, every pair of `k`-subsets misses a common
element, yet the exact minimum covering transversal size is `k + 1`, and the fractional zero-error
rate `log₂((2k + 1)/(k + 1))` is strictly less than `1`. -/
theorem kneser_helly_gap_and_fractional_rate {V : Type} [Fintype V] [DecidableEq V]
    (k : ℕ) (hV : Fintype.card V = 2 * k + 1) :
    (∀ X Y : Finset V, X.card = k → Y.card = k → ∃ i : V, i ∉ X ∧ i ∉ Y) ∧
    (∃ T : Finset V, Covers k T ∧ T.card = k + 1) ∧
    (∀ T : Finset V, Covers k T → k + 1 ≤ T.card) ∧
    bits (((2 : ℝ) * k + 1) / (k + 1)) < 1 := by
  sorry

/-- Logarithmic Schläfli synergy identity `log₂ 27 - log₂ 3 - log₂ 7 = log₂(9/7) > 0`, strict
quadratic-to-linear synergy defect `γ² L < γ L ≤ joint - a - b`, and rational `R_2` certificate
`3 * (3/2)^2 < (9/7)^8` (`log₂ 3 + 2 log₂(3/2) < 8 L`). -/
theorem schlaefli_synergy_and_R2_certificates (γ a b joint : ℝ)
    (hγ : 0 < γ) (hγ' : γ < 1)
    (ha : a ≤ γ * bits 3 + (1 - γ) * bits 10)
    (hb : b ≤ γ * bits 7 + (1 - γ) * bits 10)
    (hj : γ * bits 27 + (1 - γ) * bits 100 ≤ joint) :
    0 < synergyL ∧
    bits 27 - bits 3 - bits 7 = synergyL ∧
    γ * synergyL ≤ joint - a - b ∧
    γ ^ 2 * synergyL < joint - a - b ∧
    bits 3 + 2 * bits (3 / 2) < 8 * synergyL := by
  sorry

end CharpenayZeroError
