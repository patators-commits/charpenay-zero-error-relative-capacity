module

public import CharpenayZeroError.Defs
public import CharpenayZeroError.Core

@[expose] public section

namespace CharpenayZeroError

open scoped BigOperators

theorem schlaefli_pair_and_bose_mesner :
    (∀ x : X, ¬ S x x ∧ ¬ B x x) ∧
    (∀ x y : X, (S x y ↔ S y x) ∧ (B x y ↔ B y x)) ∧
    (∀ x y : X, x ≠ y → (S x y ↔ ¬ B x y)) ∧
    (∀ x y : X, (∑ z : X, R x z * R z y) = 6 * R x y + 5) :=
  ⟨fun x => ⟨Core.S_irrefl x, Core.B_irrefl x⟩,
   fun x y => ⟨Core.S_symm x y, Core.B_symm x y⟩,
   fun x y h => Core.complement x y h,
   fun x y => Core.R_square x y⟩

theorem schlaefli_haemers_rank_seven (K : Type) [Field K] :
    (Rmat K).rank = 7 :=
  Core.rank_seven K

private lemma joinApart_iff {V W : Type} (G : V → V → Prop) (u v : V ⊕ W) :
    JoinApart G u v ↔ Core.JoinApart G u v := by
  cases u <;> cases v <;> rfl

theorem double_blowup_injective {I A D T V W : Type}
    (G : V → V → Prop) (word : I → T → V ⊕ W)
    (fa : I → A → T → V) (fb : I → D → T → W)
    (sep : ∀ i j, i ≠ j → ∃ t, JoinApart G (word i t) (word j t))
    (recoverA : ∀ i a a', a ≠ a' → ∃ t y, word i t = Sum.inr y ∧ fa i a t ≠ fa i a' t)
    (recoverB : ∀ i b b', b ≠ b' → ∃ t x, word i t = Sum.inl x ∧ fb i b t ≠ fb i b' t) :
    Function.Injective
      (fun p : I × A × D => fun t => fill (word p.1 t) (fa p.1 p.2.1 t) (fb p.1 p.2.2 t)) := by
  have hsep : ∀ i j, i ≠ j → ∃ t, Core.JoinApart G (word i t) (word j t) := by
    intro i j hij
    obtain ⟨t, ht⟩ := sep i j hij
    exact ⟨t, (joinApart_iff G _ _).mp ht⟩
  exact Core.blowup_injective G word fa fb hsep recoverA recoverB

theorem kneser_helly_gap_and_fractional_rate {V : Type} [Fintype V] [DecidableEq V]
    (k : ℕ) (hV : Fintype.card V = 2 * k + 1) :
    (∀ X Y : Finset V, X.card = k → Y.card = k → ∃ i : V, i ∉ X ∧ i ∉ Y) ∧
    (∃ T : Finset V, Covers k T ∧ T.card = k + 1) ∧
    (∀ T : Finset V, Covers k T → k + 1 ≤ T.card) ∧
    bits (((2 : ℝ) * k + 1) / (k + 1)) < 1 := by
  have hch := Core.Helly.chromatic_exact (V := V) k hV
  exact ⟨fun X Y hX hY => Core.Helly.pair_blind k hV X Y hX hY,
         hch.1, hch.2, Core.Helly.fractional_rate_lt_one k⟩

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
  have hd := Core.defect_R1 γ a b joint hγ hγ' ha hb hj
  exact ⟨Core.L_pos, Core.sinergy_identity, hd.1, hd.2, Core.logarithmic_R2_certificate⟩

end CharpenayZeroError
