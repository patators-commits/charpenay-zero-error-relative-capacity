module

public import CharpenayZeroError.Defs
public import CharpenayZeroError.Core

@[expose] public section

namespace CharpenayZeroError

open scoped BigOperators

private lemma coord_eq_core : coord = Core.coord := rfl
private lemma R_eq_core : R = Core.R := rfl
private lemma bits_eq_core : bits = Core.bits := rfl

private lemma bits_mono_pos {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    bits x ≤ bits y := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · rw [bits_eq_core]
    exact (Core.bits_strict hx hlt).le

private lemma e_norm_raw :
    (∑ a : F, Core.e a * (Core.sgn a * Core.e a)) = -3 := by
  decide

private lemma one_shot_B_le_six (m : ℕ) (C : Fin m → (Fin 1 → X))
    (hC : IsZeroErrorCode B C) : m ≤ 6 := by
  let f : Fin m → X := fun i => C i 0
  have hR : ∀ i j : Fin m, (R (f i) (f j) : ℚ) = if i = j then 1 else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [R_eq_core, Core.R_diag]
      simp
    · obtain ⟨t, hne, hnb⟩ := hC i j hij
      have ht : t = 0 := Subsingleton.elim t 0
      subst ht
      have hs : S (f i) (f j) := (Core.complement (f i) (f j) hne).mpr hnb
      unfold S at hs
      simp [hij, hs]
  let u : Fin m → F → ℚ := fun i a => (coord (f i) a : ℚ)
  let eQ : F → ℚ := fun a => (Core.e a : ℚ)
  let sQ : F → ℚ := fun a => (Core.sgn a : ℚ)
  let lorQ : (F → ℚ) → (F → ℚ) → ℚ := fun v w => ∑ a : F, v a * (sQ a * w a)
  have lorQ_symm : ∀ v w, lorQ v w = lorQ w v := by
    intro v w
    apply Finset.sum_congr rfl
    intro a _
    ring
  have lorQ_u_u : ∀ i j : Fin m, lorQ (u i) (u j) = if i = j then 1 else 0 := by
    intro i j
    rw [← hR i j, R_eq_core, Core.R_factor (f i) (f j), ← coord_eq_core]
    simp [lorQ, u, sQ]
  have lorQ_e_u : ∀ j : Fin m, lorQ eQ (u j) = -1 := by
    intro j
    have h := congrArg (Int.cast (R := ℚ)) (Core.dual_affine (f j))
    rw [← coord_eq_core] at h
    simpa [lorQ, eQ, sQ, u] using h
  have lorQ_u_e : ∀ i : Fin m, lorQ (u i) eQ = -1 := by
    intro i
    rw [lorQ_symm, lorQ_e_u]
  have lorQ_e_e : lorQ eQ eQ = -3 := by
    have h := congrArg (Int.cast (R := ℚ)) e_norm_raw
    simpa [lorQ, eQ, sQ] using h
  let w0 : F → ℚ := fun a => eQ a + ∑ k : Fin m, u k a
  have lorQ_w0_right : ∀ v : F → ℚ, lorQ w0 v = lorQ eQ v + ∑ k : Fin m, lorQ (u k) v := by
    intro v
    dsimp only [lorQ, w0]
    simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset F)) (t := (Finset.univ : Finset (Fin m)))]
  have lorQ_w0_u : ∀ j : Fin m, lorQ w0 (u j) = 0 := by
    intro j
    rw [lorQ_w0_right, lorQ_e_u]
    simp [lorQ_u_u]
  have lorQ_u_w0 : ∀ i : Fin m, lorQ (u i) w0 = 0 := by
    intro i
    rw [lorQ_symm, lorQ_w0_u]
  have lorQ_w0_w0 : lorQ w0 w0 = -(3 + (m : ℚ)) := by
    rw [lorQ_w0_right]
    simp only [lorQ_u_w0, Finset.sum_const_zero, add_zero]
    rw [lorQ_symm, lorQ_w0_right, lorQ_e_e]
    simp only [lorQ_u_e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  let denom : ℚ := -(3 + (m : ℚ))
  have hdenom : denom ≠ 0 := by
    have hm : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
    dsimp only [denom]
    linarith
  let P : Matrix (Option (Fin m)) F ℚ :=
    Matrix.of fun o a =>
      match o with
      | none => w0 a
      | some i => u i a
  let Q : Matrix F (Option (Fin m)) ℚ :=
    Matrix.of fun a o =>
      match o with
      | none => (sQ a * w0 a) / denom
      | some j => sQ a * u j a
  have hPQ : P * Q = (1 : Matrix (Option (Fin m)) (Option (Fin m)) ℚ) := by
    ext o₁ o₂
    cases o₁ with
    | none =>
        cases o₂ with
        | none =>
            simp only [P, Q, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, ↓reduceIte]
            have hdiv : (∑ a : F, w0 a * (sQ a * w0 a / denom)) = lorQ w0 w0 / denom := by
              rw [Finset.sum_div]
              apply Finset.sum_congr rfl
              intro a _
              ring
            rw [hdiv, lorQ_w0_w0]
            exact div_self hdenom
        | some j =>
            simp only [P, Q, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, reduceCtorEq,
              ↓reduceIte]
            exact lorQ_w0_u j
    | some i =>
        cases o₂ with
        | none =>
            simp only [P, Q, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, reduceCtorEq,
              ↓reduceIte]
            have hdiv : (∑ a : F, u i a * (sQ a * w0 a / denom)) = lorQ (u i) w0 / denom := by
              rw [Finset.sum_div]
              apply Finset.sum_congr rfl
              intro a _
              ring
            rw [hdiv, lorQ_u_w0, zero_div]
        | some j =>
            simp only [P, Q, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, Option.some.injEq]
            exact lorQ_u_u i j
  have hrk : m + 1 ≤ 7 := by
    calc
      m + 1 = Fintype.card (Option (Fin m)) := by simp
      _ = (1 : Matrix (Option (Fin m)) (Option (Fin m)) ℚ).rank := by simp
      _ = (P * Q).rank := by rw [hPQ]
      _ ≤ P.rank := Matrix.rank_mul_le_left P Q
      _ ≤ Fintype.card F := Matrix.rank_le_card_width P
      _ = 7 := by simp [F]
  omega

private noncomputable def P6mat (x y : X) : ℝ :=
  (1 / 6 : ℝ) * (R x y : ℝ) + 1 / 18

private lemma P6mat_symm (x y : X) : P6mat x y = P6mat y x := by
  unfold P6mat
  rw [R_eq_core, Core.R_symm]

private lemma P6mat_idemp (x y : X) :
    (∑ z : X, P6mat x z * P6mat z y) = P6mat x y := by
  have hsq : (∑ z : X, (R x z : ℝ) * (R z y : ℝ)) = 6 * (R x y : ℝ) + 5 := by
    rw [R_eq_core]
    have h := congrArg (Int.cast (R := ℝ)) (Core.R_square x y)
    simpa using h
  have hrow1 : (∑ z : X, (R x z : ℝ)) = -9 := by
    rw [R_eq_core]
    have h := congrArg (Int.cast (R := ℝ)) (Core.R_rowsum x)
    simpa using h
  have hrow2 : (∑ z : X, (R z y : ℝ)) = -9 := by
    rw [R_eq_core]
    have h : (∑ z : X, (Core.R z y : ℝ)) = ∑ z : X, (Core.R y z : ℝ) := by
      apply Finset.sum_congr rfl
      intro z _
      rw [Core.R_symm]
    rw [h]
    have h' := congrArg (Int.cast (R := ℝ)) (Core.R_rowsum y)
    simpa using h'
  have hexp :
      (∑ z : X, P6mat x z * P6mat z y) =
        (1 / 36 : ℝ) * (∑ z : X, (R x z : ℝ) * (R z y : ℝ)) +
        (1 / 108 : ℝ) * (∑ z : X, (R x z : ℝ)) +
        (1 / 108 : ℝ) * (∑ z : X, (R z y : ℝ)) +
        (∑ _z : X, (1 / 324 : ℝ)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z _
    unfold P6mat
    ring
  rw [hexp, hsq, hrow1, hrow2]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold P6mat
  ring

private noncomputable def gramS : Core.GramRep (D := Option X) S (fun _ => 3) where
  u := fun x o =>
    match o with
    | none => 1
    | some z => 3 * P6mat x z
  handle := none
  handle_one := fun _ => rfl
  norm := by
    intro x
    unfold Core.dot
    rw [Fintype.sum_option]
    have hsum : (∑ z : X, (3 * P6mat x z) * (3 * P6mat x z)) = 9 * P6mat x x := by
      calc
        (∑ z : X, (3 * P6mat x z) * (3 * P6mat x z)) =
            9 * ∑ z : X, P6mat x z * P6mat z x := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro z _
              rw [P6mat_symm x z]
              ring
        _ = 9 * P6mat x x := by rw [P6mat_idemp x x]
    rw [hsum]
    unfold P6mat
    rw [R_eq_core, Core.R_diag x]
    norm_num
  orth := by
    intro x y hnc
    have hne : x ≠ y := fun h => hnc (Or.inl h)
    have hns : ¬ S x y := fun h => hnc (Or.inr h)
    have hb : B x y := by
      by_contra hnb
      exact hns ((Core.complement x y hne).mpr hnb)
    unfold B at hb
    unfold Core.dot
    rw [Fintype.sum_option]
    have hsum : (∑ z : X, (3 * P6mat x z) * (3 * P6mat y z)) = 9 * P6mat x y := by
      calc
        (∑ z : X, (3 * P6mat x z) * (3 * P6mat y z)) =
            9 * ∑ z : X, P6mat x z * P6mat z y := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro z _
              rw [P6mat_symm y z]
              ring
        _ = 9 * P6mat x y := by rw [P6mat_idemp x y]
    rw [hsum]
    unfold P6mat
    rw [hb]
    norm_num

@[reducible] private def IterType (V : Type) : ℕ → Type
  | 0 => PUnit
  | n + 1 => V × IterType V n

@[reducible] private def IterDom (D : Type) : ℕ → Type
  | 0 => PUnit
  | n + 1 => D × IterDom D n

private instance instFintypeIterDom (D : Type) [Fintype D] : (n : ℕ) → Fintype (IterDom D n)
  | 0 => inferInstanceAs (Fintype PUnit)
  | n + 1 =>
      letI : Fintype (IterDom D n) := instFintypeIterDom D n
      inferInstanceAs (Fintype (D × IterDom D n))

private def IterStrong {V : Type} (G : V → V → Prop) :
    (n : ℕ) → IterType V n → IterType V n → Prop
  | 0 => fun _ _ => False
  | n + 1 => Core.Strong G (IterStrong G n)

private noncomputable def iterGram {V D : Type} [Fintype D] {G : V → V → Prop} {c : ℝ}
    (A : Core.GramRep (D := D) G (fun _ => c)) :
    (n : ℕ) → Core.GramRep (D := IterDom D n) (IterStrong G n) (fun _ => c ^ n)
  | 0 =>
      { u := fun _ _ => 1
        handle := PUnit.unit
        handle_one := fun _ => rfl
        norm := fun _ => by
          change (∑ _i : PUnit, (1 : ℝ) * 1) = c ^ 0
          simp
        orth := fun x y h =>
          False.elim (h (Or.inl (Subsingleton.elim x y))) }
  | n + 1 =>
      letI : Fintype (IterDom D n) := instFintypeIterDom D n
      let B' := iterGram A n
      let T := Core.tensorRep A B'
      { u := T.u
        handle := T.handle
        handle_one := T.handle_one
        norm := fun z => (T.norm z).trans (pow_succ' c n).symm
        orth := T.orth }

private noncomputable def gramToBessel {V D : Type} [Fintype D] [DecidableEq D]
    {G : V → V → Prop} {c : ℝ} (hc : 0 < c)
    (A : Core.GramRep (D := D) G (fun _ => c)) :
    Core.BesselCertificate G (fun _ => c) where
  M := fun x y => Core.dot (A.u x) (A.u y)
  positive := fun _ => hc
  diagonal := A.norm
  orthogonal := fun x y hne hng => A.orth x y (fun h => h.elim hne hng)
  residual := by
    intro k f v
    have hcell : ∀ i j : Fin k,
        Core.dot (A.u (f i)) (A.u (f j)) - 1 =
          ∑ d ∈ (Finset.univ : Finset D).erase A.handle, A.u (f i) d * A.u (f j) d := by
      intro i j
      unfold Core.dot
      have hmem : A.handle ∈ (Finset.univ : Finset D) := Finset.mem_univ A.handle
      rw [← Finset.add_sum_erase _ _ hmem, A.handle_one (f i), A.handle_one (f j)]
      ring
    have hsq :
        (∑ i : Fin k, ∑ j : Fin k,
          v i * (Core.dot (A.u (f i)) (A.u (f j)) - 1) * v j) =
          ∑ d ∈ (Finset.univ : Finset D).erase A.handle,
            (∑ i : Fin k, v i * A.u (f i) d) ^ 2 := by
      calc
        (∑ i : Fin k, ∑ j : Fin k,
          v i * (Core.dot (A.u (f i)) (A.u (f j)) - 1) * v j) =
            ∑ i : Fin k, ∑ j : Fin k,
              ∑ d ∈ (Finset.univ : Finset D).erase A.handle,
                (v i * A.u (f i) d) * (v j * A.u (f j) d) := by
              apply Finset.sum_congr rfl
              intro i _
              apply Finset.sum_congr rfl
              intro j _
              rw [hcell i j, Finset.mul_sum, Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro d _
              ring
        _ = ∑ i : Fin k, ∑ d ∈ (Finset.univ : Finset D).erase A.handle,
              ∑ j : Fin k, (v i * A.u (f i) d) * (v j * A.u (f j) d) := by
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.sum_comm]
        _ = ∑ d ∈ (Finset.univ : Finset D).erase A.handle,
              (∑ i : Fin k, v i * A.u (f i) d) ^ 2 := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro d _
              rw [pow_two, Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.mul_sum]
    rw [hsq]
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

private def toIter {V : Type} : {n : ℕ} → (Fin n → V) → IterType V n
  | 0, _ => PUnit.unit
  | _ + 1, w => (w 0, toIter (fun i => w i.succ))

private lemma toIter_apart {V : Type} (G : V → V → Prop) :
    ∀ {n : ℕ} (u v : Fin n → V),
      WordApart G u v →
      toIter u ≠ toIter v ∧ ¬ IterStrong G n (toIter u) (toIter v)
  | 0, _, _, ⟨t, _⟩ => Fin.elim0 t
  | n + 1, u, v, ⟨t, ht⟩ => by
      cases t using Fin.cases with
      | zero =>
          refine ⟨?_, ?_⟩
          · intro heq
            exact ht.1 (congrArg Prod.fst heq)
          · intro hstr
            rcases hstr.2.1 with heq | hg
            · exact ht.1 heq
            · exact ht.2 hg
      | succ i =>
          have ih := toIter_apart G (fun k => u k.succ) (fun k => v k.succ) ⟨i, ht⟩
          refine ⟨?_, ?_⟩
          · intro heq
            exact ih.1 (congrArg Prod.snd heq)
          · intro hstr
            rcases hstr.2.2 with heq | hg
            · exact ih.1 heq
            · exact ih.2 hg

private lemma block_S_le_pow (n m : ℕ) (C : Fin m → (Fin n → X))
    (hC : IsZeroErrorCode S C) : m ≤ 3 ^ n := by
  classical
  let f : Fin m → IterType X n := fun i => toIter (C i)
  have hf : Core.Independent (IterStrong S n) f := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      by_contra hne
      exact (toIter_apart S (C i) (C j) (hC i j hne)).1 hij
    · intro i j hij
      exact (toIter_apart S (C i) (C j) (hC i j hij)).2
  have hb := gramToBessel (by positivity : (0 : ℝ) < (3 : ℝ) ^ n) (iterGram gramS n)
  have hle : (m : ℝ) ≤ (3 : ℝ) ^ n :=
    Core.constant_bessel (by positivity : (0 : ℝ) < (3 : ℝ) ^ n) hb f hf
  exact_mod_cast hle

private lemma prod_sum_fin : ∀ (n : ℕ) (f : Fin n → F → ℚ),
    (∏ t : Fin n, ∑ a : F, f t a) = ∑ g : Fin n → F, ∏ t : Fin n, f t (g t)
  | 0, _ => by simp
  | n + 1, f => by
      rw [Fin.prod_univ_succ, prod_sum_fin n (fun t a => f t.succ a), Finset.sum_mul]
      symm
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => F))]
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g _
      rw [Fin.prod_univ_succ]
      simp [Fin.consEquiv]

private lemma block_B_le_pow (n m : ℕ) (C : Fin m → (Fin n → X))
    (hC : IsZeroErrorCode B C) : m ≤ 7 ^ n := by
  let P : Matrix (Fin m) (Fin n → F) ℚ :=
    Matrix.of fun i g => ∏ t : Fin n, (coord (C i t) (g t) : ℚ)
  let Q : Matrix (Fin n → F) (Fin m) ℚ :=
    Matrix.of fun g j => ∏ t : Fin n, ((Core.sgn (g t) * coord (C j t) (g t) : ℤ) : ℚ)
  have hPQ : P * Q = (1 : Matrix (Fin m) (Fin m) ℚ) := by
    ext i j
    simp only [P, Q, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    have hfactor :
        (∑ g : Fin n → F,
          (∏ t : Fin n, (coord (C i t) (g t) : ℚ)) *
          (∏ t : Fin n, ((Core.sgn (g t) : ℚ) * (coord (C j t) (g t) : ℚ)))) =
        ∏ t : Fin n, (R (C i t) (C j t) : ℚ) := by
      calc
        (∑ g : Fin n → F,
          (∏ t : Fin n, (coord (C i t) (g t) : ℚ)) *
          (∏ t : Fin n, ((Core.sgn (g t) : ℚ) * (coord (C j t) (g t) : ℚ)))) =
            ∑ g : Fin n → F,
              ∏ t : Fin n,
                ((coord (C i t) (g t) : ℚ) *
                  ((Core.sgn (g t) : ℚ) * (coord (C j t) (g t) : ℚ))) := by
              apply Finset.sum_congr rfl
              intro g _
              exact Finset.prod_mul_distrib.symm
        _ = ∏ t : Fin n,
              ∑ a : F,
                (coord (C i t) a : ℚ) * ((Core.sgn a : ℚ) * (coord (C j t) a : ℚ)) := by
              rw [prod_sum_fin]
        _ = ∏ t : Fin n, (R (C i t) (C j t) : ℚ) := by
              apply Finset.prod_congr rfl
              intro t _
              rw [R_eq_core, Core.R_factor (C i t) (C j t), ← coord_eq_core]
              simp
    simp only [Int.cast_mul]
    rw [hfactor]
    by_cases hij : i = j
    · subst hij
      rw [R_eq_core]
      simp [Core.R_diag]
    · simp only [hij, ↓reduceIte]
      obtain ⟨t₀, hne, hnb⟩ := hC i j hij
      have hs : S (C i t₀) (C j t₀) := (Core.complement (C i t₀) (C j t₀) hne).mpr hnb
      unfold S at hs
      refine Finset.prod_eq_zero (Finset.mem_univ t₀) ?_
      simp [hs]
  calc
    m = Fintype.card (Fin m) := by simp
    _ = (1 : Matrix (Fin m) (Fin m) ℚ).rank := by simp
    _ = (P * Q).rank := by rw [hPQ]
    _ ≤ P.rank := Matrix.rank_mul_le_left P Q
    _ ≤ Fintype.card (Fin n → F) := Matrix.rank_le_card_width P
    _ = 7 ^ n := by simp [F]

private lemma block_S_achieve (n : ℕ) :
    ∃ C : Fin (3 ^ n) → (Fin n → X), IsZeroErrorCode S C := by
  let e3 : Fin (3 ^ n) ≃ (Fin n → Fin 3) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  refine ⟨fun i t => Core.triple (e3 i t), fun i j hij => ?_⟩
  obtain ⟨t, ht⟩ := Function.ne_iff.mp (e3.injective.ne hij)
  exact ⟨t, Core.triple_independent.1.ne ht, Core.triple_independent.2 _ _ ht⟩

private lemma block_Strong_achieve (n : ℕ) :
    ∃ C : Fin (27 ^ n) → (Fin n → X × X), IsZeroErrorCode (Strong S B) C := by
  let e27 : Fin (27 ^ n) ≃ (Fin n → X) :=
    (Fintype.equivFinOfCardEq (by simp [X])).symm
  refine ⟨fun i t => Core.diagonal (e27 i t), fun i j hij => ?_⟩
  obtain ⟨t, ht⟩ := Function.ne_iff.mp (e27.injective.ne hij)
  exact ⟨t, Core.diagonal_independent.1.ne ht, Core.diagonal_independent.2 _ _ ht⟩

private lemma rate_pow_le {m base n : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hle : m ≤ base ^ n) :
    bits (m : ℝ) / n ≤ bits (base : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hleR : (m : ℝ) ≤ (base : ℝ) ^ n := by exact_mod_cast hle
  have hbits : bits (m : ℝ) ≤ (n : ℝ) * bits (base : ℝ) := by
    calc
      bits (m : ℝ) ≤ bits ((base : ℝ) ^ n) := bits_mono_pos hmR hleR
      _ = (n : ℝ) * bits (base : ℝ) := by
        rw [bits_eq_core, Core.bits_pow]
  rw [div_le_iff₀ hnR]
  linarith

private lemma rate_pow_eq (base n : ℕ) (hn : 0 < n) :
    bits ((base ^ n : ℕ) : ℝ) / n = bits (base : ℝ) := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Nat.cast_pow, bits_eq_core, Core.bits_pow]
  exact mul_div_cancel_left₀ (Core.bits (base : ℝ)) hnR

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
  refine ⟨fun x y h => Core.complement x y h,
    fun K _ => Core.rank_seven K,
    ⟨⟨fun i _ => Core.six i,
      fun i j hij => ⟨0, Core.six_independent.1.ne hij, Core.six_independent.2 i j hij⟩⟩,
      one_shot_B_le_six⟩,
    fun n => ⟨block_S_achieve n, block_S_le_pow n, block_B_le_pow n, block_Strong_achieve n⟩,
    ?_⟩
  intro n mS mB CS CB hn hmS hmB hCS hCB
  have hS : bits (mS : ℝ) / n ≤ bits 3 := by
    simpa using rate_pow_le hn hmS (block_S_le_pow n mS CS hCS)
  have hB : bits (mB : ℝ) / n ≤ bits 7 := by
    simpa using rate_pow_le hn hmB (block_B_le_pow n mB CB hCB)
  have h27 : bits ((27 ^ n : ℕ) : ℝ) / n = bits 27 := by
    simpa using rate_pow_eq 27 n hn
  have hsyn : bits 27 - bits 3 - bits 7 = synergyL := Core.sinergy_identity
  exact ⟨Core.L_pos, by linarith⟩

private lemma apart_product_of_fst {V W : Type} (G : V → V → Prop)
    (u v : V × W) (h : Apart G u.1 v.1) :
    Apart (ProductJoinChannel G) u v := by
  refine ⟨fun heq => h.1 (congrArg Prod.fst heq), ?_⟩
  intro hstr
  rcases hstr.2.1 with heq | hg
  · exact h.1 heq
  · exact h.2 hg

private lemma apart_product_of_snd {V W : Type} (G : V → V → Prop)
    (u v : V × W) (h : u.2 ≠ v.2) :
    Apart (ProductJoinChannel G) u v := by
  refine ⟨fun heq => h (congrArg Prod.snd heq), ?_⟩
  intro hstr
  rcases hstr.2.2 with heq | hf
  · exact h heq
  · exact hf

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
  have hword : ∀ p q : Fin M₀ × Fin M₁ × Fin M₂, p ≠ q →
      WordApart (ProductJoinChannel G)
        (fun t => fill (word p.1 t) (fa p.1 p.2.1 t) (fb p.1 p.2.2 t))
        (fun t => fill (word q.1 t) (fa q.1 q.2.1 t) (fb q.1 q.2.2 t)) := by
    rintro ⟨i, a, b⟩ ⟨j, a', b'⟩ hpq
    by_cases hij : i ≠ j
    · obtain ⟨t, ht⟩ := sep i j hij
      refine ⟨t, ?_⟩
      dsimp only
      cases hwi : word i t with
      | inl x =>
          cases hwj : word j t with
          | inl x' =>
              rw [hwi, hwj] at ht
              exact apart_product_of_fst G _ _ ht
          | inr y' =>
              rw [hwi, hwj] at ht
              exact False.elim ht
      | inr y =>
          cases hwj : word j t with
          | inl x' =>
              rw [hwi, hwj] at ht
              exact False.elim ht
          | inr y' =>
              rw [hwi, hwj] at ht
              exact apart_product_of_snd G _ _ ht
    · push Not at hij
      subst hij
      by_cases ha : a ≠ a'
      · obtain ⟨t, y, hy, hap⟩ := recoverA i a a' ha
        refine ⟨t, apart_product_of_fst G _ _ ?_⟩
        simpa [hy, fill] using hap
      · push Not at ha
        subst ha
        have hb : b ≠ b' := fun h => hpq (by simp [h])
        obtain ⟨t, x, hx, hne⟩ := recoverB i b b' hb
        refine ⟨t, apart_product_of_snd G _ _ ?_⟩
        simpa [hx, fill] using hne
  refine ⟨hword, ?_⟩
  let eProd : Fin (M₀ * M₁ * M₂) ≃ Fin M₀ × Fin M₁ × Fin M₂ :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_prod, Nat.mul_assoc])).symm
  refine ⟨fun k t => fill (word (eProd k).1 t) (fa (eProd k).1 (eProd k).2.1 t)
      (fb (eProd k).1 (eProd k).2.2 t),
    fun k₁ k₂ hk => hword (eProd k₁) (eProd k₂) (eProd.injective.ne hk),
    ?_⟩
  intro _ hM₀ hM₁ hM₂
  have h0 : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀
  have h1 : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast hM₁
  have h2 : (0 : ℝ) < (M₂ : ℝ) := by exact_mod_cast hM₂
  rw [Nat.cast_mul, Nat.cast_mul, bits_eq_core,
    Core.bits_mul (mul_pos h0 h1) h2, Core.bits_mul h0 h1]

private lemma noiseless_code_le_pow {α : Type} [Fintype α] {m n : ℕ}
    (C : Fin m → (Fin n → α)) (hC : IsZeroErrorCode (fun _ _ => False) C) :
    m ≤ (Fintype.card α) ^ n := by
  have hinj : Function.Injective C := by
    intro i j hij
    by_contra hne
    obtain ⟨t, ht, _⟩ := hC i j hne
    exact ht (congrFun hij t)
  calc
    m = Fintype.card (Fin m) := by simp
    _ ≤ Fintype.card (Fin n → α) := Fintype.card_le_of_injective C hinj
    _ = (Fintype.card α) ^ n := by simp

private lemma noiseless_fin_achieve (k n : ℕ) :
    ∃ C : Fin (k ^ n) → (Fin n → Fin k), IsZeroErrorCode (fun _ _ => False) C := by
  let ek : Fin (k ^ n) ≃ (Fin n → Fin k) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  refine ⟨fun i t => ek i t, fun i j hij => ?_⟩
  obtain ⟨t, ht⟩ := Function.ne_iff.mp (ek.injective.ne hij)
  exact ⟨t, ht, id⟩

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
  refine ⟨?_, ?_, ?_⟩
  · intro A T inp twinInp orig twin mass hsame hmass horig htwin hlo1 hlo2
    let W : Core.Witness62 A T :=
      { input := inp
        twinInput := twinInp
        original := orig
        twin := twin
        mass := mass
        sameInput := hsame
        massRange := hmass
        originalUpper := horig
        twinUpper := htwin
        originalLower := hlo1
        twinLower := hlo2 }
    exact Core.OQ1_62 W
  · intro T score mass line full factorOpt hup h0 h1 hconc hmline hfull hfac
    let W : Core.Witness63 T :=
      { score := score
        mass := mass
        line := line
        full := full
        factorOptimal := factorOpt
        upper := hup
        zero := h0
        one := h1
        concavity := hconc
        massLine := hmline
        fullLine := hfull
        factorZero := hfac }
    exact ⟨Core.continuum_injective W, fun t ht ht' => Core.OQ1_63 W t ht ht'⟩
  · intro γ n mS mT₁ mB mT₂ CS CT₁ CB CT₂ hγ hγ' hn hmS hmT₁ hmB hmT₂ hCS hCT₁ hCB hCT₂
    obtain ⟨CJ, hCJ⟩ := block_Strong_achieve n
    obtain ⟨CTJ, hCTJ⟩ := noiseless_fin_achieve 100 n
    refine ⟨CJ, CTJ, hCJ, hCTJ, ?_⟩
    dsimp only
    have hS : bits (mS : ℝ) / n ≤ bits 3 := by
      simpa using rate_pow_le hn hmS (block_S_le_pow n mS CS hCS)
    have hB : bits (mB : ℝ) / n ≤ bits 7 := by
      simpa using rate_pow_le hn hmB (block_B_le_pow n mB CB hCB)
    have hT1_card : mT₁ ≤ 10 ^ n := by
      simpa using noiseless_code_le_pow CT₁ hCT₁
    have hT2_card : mT₂ ≤ 10 ^ n := by
      simpa using noiseless_code_le_pow CT₂ hCT₂
    have hT1 : bits (mT₁ : ℝ) / n ≤ bits 10 := by
      simpa using rate_pow_le hn hmT₁ hT1_card
    have hT2 : bits (mT₂ : ℝ) / n ≤ bits 10 := by
      simpa using rate_pow_le hn hmT₂ hT2_card
    have h27 : bits ((27 ^ n : ℕ) : ℝ) / n = bits 27 := by
      simpa using rate_pow_eq 27 n hn
    have h100 : bits ((100 ^ n : ℕ) : ℝ) / n = bits 100 := by
      simpa using rate_pow_eq 100 n hn
    have h1mγ : 0 ≤ 1 - γ := by linarith
    have ha : γ * (bits (mS : ℝ) / n) + (1 - γ) * (bits (mT₁ : ℝ) / n) ≤
        γ * bits 3 + (1 - γ) * bits 10 :=
      add_le_add (mul_le_mul_of_nonneg_left hS hγ.le) (mul_le_mul_of_nonneg_left hT1 h1mγ)
    have hb : γ * (bits (mB : ℝ) / n) + (1 - γ) * (bits (mT₂ : ℝ) / n) ≤
        γ * bits 7 + (1 - γ) * bits 10 :=
      add_le_add (mul_le_mul_of_nonneg_left hB hγ.le) (mul_le_mul_of_nonneg_left hT2 h1mγ)
    have hj : γ * bits 27 + (1 - γ) * bits 100 ≤
        γ * (bits ((27 ^ n : ℕ) : ℝ) / n) + (1 - γ) * (bits ((100 ^ n : ℕ) : ℝ) / n) := by
      rw [h27, h100]
    have hd := Core.defect_R1 γ _ _ _ hγ hγ' ha hb hj
    have hsq := Core.strict_square_gap γ hγ hγ'
    exact ⟨hsq.1, hsq.2, hd.1, Core.logarithmic_R2_certificate⟩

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
  have hch := Core.Helly.chromatic_exact (V := V) k hV
  refine ⟨fun A₁ A₂ h1 h2 => Core.Helly.pair_blind k hV A₁ A₂ h1 h2, ?_, hch, ?_, ?_, ?_⟩
  · intro Y₁ Y₂ h1 h2
    have hunion : (Y₁ ∪ Y₂).card ≤ 2 * k + 1 := by
      calc
        (Y₁ ∪ Y₂).card ≤ Fintype.card V := Finset.card_le_univ _
        _ = 2 * k + 1 := hV
    have hadd := Finset.card_union_add_card_inter Y₁ Y₂
    have hpos : 0 < (Y₁ ∩ Y₂).card := by omega
    exact Finset.card_pos.mp hpos
  · constructor
    · let p₀ : V → ℝ := fun _ => 1 / ((k : ℝ) + 1)
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hpack : FractionalListPacking k p₀ := by
        refine ⟨fun _ => by positivity, ?_⟩
        intro Y hY
        simp only [p₀, Finset.sum_const, hY, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        rw [mul_one_div_cancel hk1.ne']
      have hsum : (∑ v : V, p₀ v) = ((2 : ℝ) * k + 1) / (k + 1) := by
        simp only [p₀, Finset.sum_const, Finset.card_univ, hV, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        ring
      have hpos : 0 < ∑ v : V, p₀ v := by
        rw [hsum]
        positivity
      exact ⟨p₀, hpack, hpos, by rw [hsum]⟩
    · rintro r ⟨p, hp, hsum_pos, rfl⟩
      have : NeZero (2 * k + 1) := ⟨by omega⟩
      let eV : Fin (2 * k + 1) ≃ V := (Fintype.equivFinOfCardEq hV).symm
      let emb₀ : Fin (k + 1) ↪ Fin (2 * k + 1) :=
        ⟨fun j => ⟨j.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      let shiftSet : Fin (2 * k + 1) → Finset V := fun i =>
        Finset.univ.map ((emb₀.trans (Equiv.addLeft i).toEmbedding).trans eV.toEmbedding)
      have hshift_le : ∀ i : Fin (2 * k + 1),
          (∑ j : Fin (k + 1), p (eV (i + emb₀ j))) ≤ 1 := by
        intro i
        have hcard : (shiftSet i).card = k + 1 := by simp [shiftSet]
        have hle := hp.2 (shiftSet i) hcard
        simpa [shiftSet] using hle
      have hdouble :
          ((k : ℝ) + 1) * (∑ v : V, p v) ≤ (2 : ℝ) * k + 1 := by
        have h1 :
            (∑ i : Fin (2 * k + 1), ∑ j : Fin (k + 1), p (eV (i + emb₀ j))) ≤
              ∑ _i : Fin (2 * k + 1), (1 : ℝ) :=
          Finset.sum_le_sum (fun i _ => hshift_le i)
        have h2 :
            (∑ i : Fin (2 * k + 1), ∑ j : Fin (k + 1), p (eV (i + emb₀ j))) =
              ((k : ℝ) + 1) * (∑ v : V, p v) := by
          rw [Finset.sum_comm]
          have hinner : ∀ j : Fin (k + 1),
              (∑ i : Fin (2 * k + 1), p (eV (i + emb₀ j))) = ∑ v : V, p v := by
            intro j
            exact Equiv.sum_comp ((Equiv.addRight (emb₀ j)).trans eV) p
          simp_rw [hinner]
          simp [Nat.cast_add]
        have h3 : (∑ _i : Fin (2 * k + 1), (1 : ℝ)) = (2 : ℝ) * k + 1 := by
          simp [Nat.cast_add, Nat.cast_mul]
        linarith
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have htot_le : (∑ v : V, p v) ≤ ((2 : ℝ) * k + 1) / ((k : ℝ) + 1) := by
        rw [le_div_iff₀ hk1]
        linarith
      exact bits_mono_pos hsum_pos htot_le
  · have hrat := Core.Helly.fractional_ratio_strict k hk
    have hlog1 : bits 1 = 0 := by simp [bits]
    rw [← hlog1]
    exact Core.bits_strict (by norm_num) hrat
  · exact Core.Helly.fractional_rate_lt_one k

end CharpenayZeroError
