module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.Bounds.Basic

@[expose] public section

/-!
# Schläfli–Haemers All-Blocklength Zero-Error Capacity Separation, Double-Blowup Product Codes, and Kneser Fractional List-Capacity Gaps

Standalone statement surface formalizing unconditional all-blocklength Shannon zero-error block-code
capacity bounds on the 27-vertex Schläfli/Clebsch complementary pair (`C₀(S) = log₂ 3`,
`α(B) = 6`, `C₀(B) ≤ log₂ 7`, `C₀(S ☒ B) ≥ log₂ 27`, super-additive rate gap `≥ log₂(9/7)` for
every blocklength `n ≥ 1`), double-blowup zero-error block codes in product channels, relative
zero-error rate non-reconstruction and `74`-vertex subcode rate gaps addressing Open Questions 1 & 2
of Charpenay, Le Treust, and Roumy (*IEEE Trans. Inf. Theory* 2026; companion preprint
`doi:10.5281/zenodo.25430009`), and exact fractional list-channel capacity on Kneser hypergraphs.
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

def Conf {V : Type} (G : V → V → Prop) (x y : V) : Prop :=
  x = y ∨ G x y

def Apart {V : Type} (G : V → V → Prop) (x y : V) : Prop :=
  x ≠ y ∧ ¬ G x y

def Strong {V W : Type} (G : V → V → Prop) (H : W → W → Prop) : (V × W) → (V × W) → Prop :=
  fun x y => x ≠ y ∧ Conf G x.1 y.1 ∧ Conf H x.2 y.2

def ProductJoinChannel {V W : Type} (G : V → V → Prop) : (V × W) → (V × W) → Prop :=
  Strong G (fun _ _ => False)

def WordApart {V : Type} {n : ℕ} (G : V → V → Prop) (u v : Fin n → V) : Prop :=
  ∃ t : Fin n, Apart G (u t) (v t)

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

def Covers {V : Type} (k : ℕ) (T : Finset V) : Prop :=
  ∀ A : Finset V, A.card = k → ∃ i ∈ T, i ∉ A

def FractionalListPacking {V : Type} [Fintype V] (k : ℕ) (p : V → ℝ) : Prop :=
  (∀ v : V, 0 ≤ p v) ∧ ∀ Y : Finset V, Y.card = k + 1 → ∑ v ∈ Y, p v ≤ 1

def Peak {T : Type} (f : T → ℝ) (x : T) : Prop := ∀ y, f y ≤ f x
def Peaks {T : Type} (f : T → ℝ) : Set T := {x | Peak f x}

def Envelope {T : Type} (f mass : T → ℝ) (a b : ℝ) : Prop :=
  ∀ x, f x ≤ mass x * a + (1 - mass x) * b

noncomputable def bits (x : ℝ) : ℝ := Real.log x / Real.log 2
noncomputable def synergyL : ℝ := bits (9 / 7)


/-- **Schläfli–Haemers All-Blocklength Zero-Error Capacity Separation**:
on the complementary 27-vertex Lorentz graph pair `(S, B)` (`R² = 6 R + 5 J`, `(Rmat K).rank = 7`
over every field `K`):
(1) `B` has exact 1-shot zero-error capacity `α(B) = 6` (`6` codewords achieved, every 1-shot
zero-error code has size `≤ 6`);
(2) for **every** blocklength `n : ℕ`, `S` achieves `3^n` zero-error codewords and **every**
`n`-shot zero-error block code on `S` has size `≤ 3^n` (exact Shannon capacity `C₀(S) = log₂ 3`);
(3) for **every** blocklength `n : ℕ`, **every** `n`-shot zero-error block code on `B` has size
`≤ 7^n` (Haemers' tensor-rank capacity upper bound `C₀(B) ≤ log₂ 7`); and
(4) for **every** blocklength `n ≥ 1`, `Strong S B` achieves an explicit `27^n`-word zero-error
block code whose per-channel rate exceeds the sum of **any** positive-size `n`-shot zero-error
code rates on `S` and `B` by at least `synergyL = log₂(9/7) > 0`. -/
theorem schlaefli_haemers_all_blocklength_capacity_separation :
    (∀ x y : X, x ≠ y → (S x y ↔ ¬ B x y)) ∧
    (∀ K : Type, [Field K] → (Rmat K).rank = 7) ∧
    ((∃ C : Fin 6 → (Fin 1 → X), IsZeroErrorCode B C) ∧
      ∀ (m : ℕ) (C : Fin m → (Fin 1 → X)), IsZeroErrorCode B C → m ≤ 6) ∧
    (∀ n : ℕ,
      (∃ C : Fin (3 ^ n) → (Fin n → X), IsZeroErrorCode S C) ∧
      (∀ (m : ℕ) (C : Fin m → (Fin n → X)), IsZeroErrorCode S C → m ≤ 3 ^ n) ∧
      (∀ (m : ℕ) (C : Fin m → (Fin n → X)), IsZeroErrorCode B C → m ≤ 7 ^ n) ∧
      (∃ C : Fin (27 ^ n) → (Fin n → X × X), IsZeroErrorCode (Strong S B) C)) ∧
    (∀ (n mS mB : ℕ) (CS : Fin mS → (Fin n → X)) (CB : Fin mB → (Fin n → X)),
      0 < n → 0 < mS → 0 < mB →
      IsZeroErrorCode S CS → IsZeroErrorCode B CB →
      0 < synergyL ∧
      bits (mS : ℝ) / n + bits (mB : ℝ) / n + synergyL ≤ bits ((27 ^ n : ℕ) : ℝ) / n) := by
  sorry

/-- **Double-Blowup Zero-Error Block-Code Construction in Product Channels**:
given an `n`-shot `JoinApart G`-distinguishable skeleton code of size `M₀` into `V ⊕ W` and
inner recovery codebooks of sizes `M₁` (into `V`) and `M₂` (into `W`) recoverable on the two
complementary coordinates, the composite double-blowup encoder produces pairwise zero-error
distinguishable codewords `WordApart (ProductJoinChannel G)` in `(V × W)^n`, yielding an explicit
`M₀ * M₁ * M₂`-word zero-error block code of rate `(log₂ M₀ + log₂ M₁ + log₂ M₂) / n`. -/
theorem double_blowup_product_channel_zero_error_code
    {V W : Type} (G : V → V → Prop) (n M₀ M₁ M₂ : ℕ)
    (word : Fin M₀ → Fin n → V ⊕ W)
    (fa : Fin M₀ → Fin M₁ → Fin n → V)
    (fb : Fin M₀ → Fin M₂ → Fin n → W)
    (sep : ∀ i j, i ≠ j → ∃ t : Fin n, JoinApart G (word i t) (word j t))
    (recoverA : ∀ i a a', a ≠ a' → ∃ t y, word i t = Sum.inr y ∧ Apart G (fa i a t) (fa i a' t))
    (recoverB : ∀ i b b', b ≠ b' → ∃ t x, word i t = Sum.inl x ∧ fb i b t ≠ fb i b' t) :
    (∀ p q : Fin M₀ × Fin M₁ × Fin M₂, p ≠ q →
      WordApart (ProductJoinChannel G)
        (fun t => fill (word p.1 t) (fa p.1 p.2.1 t) (fb p.1 p.2.2 t))
        (fun t => fill (word q.1 t) (fa q.1 q.2.1 t) (fb q.1 q.2.2 t))) ∧
    ∃ C : Fin (M₀ * M₁ * M₂) → (Fin n → V × W),
      IsZeroErrorCode (ProductJoinChannel G) C ∧
      (0 < n → 0 < M₀ → 0 < M₁ → 0 < M₂ →
        bits ((M₀ * M₁ * M₂ : ℕ) : ℝ) / n =
          (bits (M₀ : ℝ) + bits (M₁ : ℝ) + bits (M₂ : ℝ)) / n) := by
  sorry

/-- **Charpenay–Le Treust–Roumy Relative Zero-Error Rate Non-Reconstruction (`62`/`63` Vertices) &
`74`-Vertex All-Blocklength Synergy Gap**:
(1) under the `62`-vertex `(27, 24, 21)` envelope separation, two joint distributions sharing
identical marginal input support have disjoint zero-error rate maximizer sets `Peaks`, ruling out
any reconstruction map `Ψ` from marginal input support to optimal couplings;
(2) under the `63`-vertex equal-weight envelope (`bits 3 + bits 9 = bits 27`), an injective
continuum `(0, 1) → T` of interior couplings simultaneously attains `bits 27` while none is
factor-optimal; and
(3) on the `37 + 37 = 74`-vertex disjoint-union channels `(S, Fin 10)` and `(B, Fin 10)` versus
`(Strong S B, Fin 100)`, for **every** blocklength `n ≥ 1`, every `γ ∈ (0, 1)`, and **every**
positive-size `n`-shot zero-error component block codes `(CS, CT₁)` and `(CB, CT₂)`, there exist
explicit `n`-shot zero-error joint codes `(CJ_core, CJ_tail)` of sizes `(27^n, 100^n)` whose
`(γ, 1 - γ)`-weighted zero-error block rate exceeds the sum of the two marginal weighted block
rates by at least `γ * synergyL > γ^2 * synergyL > 0` (together with the connected `R₂` skew gap
`bits 3 + 2 * bits (3 / 2) < 8 * synergyL`). -/
theorem charpenay_relative_capacity_and_74_vertex_gap :
    (∀ {A T : Type} (inp twinInp : Set A) (orig twin mass : T → ℝ),
      inp = twinInp →
      (∀ x, 0 ≤ mass x ∧ mass x ≤ 1) →
      Envelope orig mass (bits 27) (bits 24) →
      Envelope twin mass (bits 21) (bits 24) →
      (∃ x, bits 27 ≤ orig x) →
      (∃ x, bits 24 ≤ twin x) →
      Disjoint (Peaks orig) (Peaks twin) ∧
      ¬ ∃ Ψ : Set A → Set T, Ψ inp = Peaks orig ∧ Ψ twinInp = Peaks twin) ∧
    (∀ {T : Type} (score mass : T → ℝ) (line : ℝ → T) (full factorOpt : T → Prop),
      Envelope score mass (bits 27) (bits 27) →
      bits 27 ≤ score (line 0) →
      bits 27 ≤ score (line 1) →
      (∀ t, 0 ≤ t → t ≤ 1 → t * score (line 1) + (1 - t) * score (line 0) ≤ score (line t)) →
      (∀ t, mass (line t) = t) →
      (∀ t, 0 < t → t < 1 → full (line t)) →
      (∀ x, factorOpt x → mass x = 0) →
      Function.Injective line ∧
      ∀ t, 0 < t → t < 1 →
        Peak score (line t) ∧ score (line t) = bits 27 ∧ full (line t) ∧ ¬ factorOpt (line t)) ∧
    (∀ (γ : ℝ) (n mS mT₁ mB mT₂ : ℕ)
      (CS : Fin mS → (Fin n → X)) (CT₁ : Fin mT₁ → (Fin n → Fin 10))
      (CB : Fin mB → (Fin n → X)) (CT₂ : Fin mT₂ → (Fin n → Fin 10)),
      0 < γ → γ < 1 → 0 < n →
      0 < mS → 0 < mT₁ → 0 < mB → 0 < mT₂ →
      IsZeroErrorCode S CS →
      IsZeroErrorCode (fun _ _ => False) CT₁ →
      IsZeroErrorCode B CB →
      IsZeroErrorCode (fun _ _ => False) CT₂ →
      ∃ (CJ : Fin (27 ^ n) → (Fin n → X × X))
        (CTJ : Fin (100 ^ n) → (Fin n → Fin 100)),
        IsZeroErrorCode (Strong S B) CJ ∧
        IsZeroErrorCode (fun _ _ => False) CTJ ∧
        let R₁ := γ * (bits (mS : ℝ) / n) + (1 - γ) * (bits (mT₁ : ℝ) / n)
        let R₂ := γ * (bits (mB : ℝ) / n) + (1 - γ) * (bits (mT₂ : ℝ) / n)
        let R_joint := γ * (bits ((27 ^ n : ℕ) : ℝ) / n) +
          (1 - γ) * (bits ((100 ^ n : ℕ) : ℝ) / n)
        0 < γ ^ 2 * synergyL ∧
        γ ^ 2 * synergyL < γ * synergyL ∧
        γ * synergyL ≤ R_joint - R₁ - R₂ ∧
        bits 3 + 2 * bits (3 / 2) < 8 * synergyL) := by
  sorry

/-- **Kneser Hypergraph List-Confusion Channel: Exact Fractional Zero-Error Capacity vs. Pairwise
Blindness**: on an alphabet `V` of size `2k + 1` (`k ≥ 1`) whose receiver outputs are `(k + 1)`-lists
(equivalently, `k`-erasure events):
(1) every pair of `k`-ambiguity events misses a common symbol and every pair of `(k + 1)`-lists
intersects (so 1-shot deterministic zero-error capacity collapses to `1` message / `0` bits while
pairwise ambiguity tests fail to certify full resolution);
(2) the exact minimum zero-error resolving subalphabet (`Covers k T`) has size `k + 1`; and
(3) the exact maximum fractional zero-error list-channel rate over **all** `FractionalListPacking k p`
is `log₂((2k + 1)/(k + 1)) ∈ (0, 1)`. -/
theorem kneser_hypergraph_list_vs_pairwise_zero_error_gap
    {V : Type} [Fintype V] [DecidableEq V]
    (k : ℕ) (hk : 0 < k) (hV : Fintype.card V = 2 * k + 1) :
    (∀ A₁ A₂ : Finset V, A₁.card = k → A₂.card = k → ∃ v : V, v ∉ A₁ ∧ v ∉ A₂) ∧
    (∀ Y₁ Y₂ : Finset V, Y₁.card = k + 1 → Y₂.card = k + 1 → (Y₁ ∩ Y₂).Nonempty) ∧
    ((∃ T : Finset V, Covers k T ∧ T.card = k + 1) ∧
      ∀ T : Finset V, Covers k T → k + 1 ≤ T.card) ∧
    IsGreatest
      {r : ℝ | ∃ p : V → ℝ, FractionalListPacking k p ∧ 0 < ∑ v : V, p v ∧ r = bits (∑ v : V, p v)}
      (bits (((2 : ℝ) * k + 1) / (k + 1))) ∧
    0 < bits (((2 : ℝ) * k + 1) / (k + 1)) ∧
    bits (((2 : ℝ) * k + 1) / (k + 1)) < 1 := by
  sorry

end CharpenayZeroError
