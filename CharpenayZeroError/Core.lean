module

public import Mathlib

@[expose] public section

open Finset

set_option maxHeartbeats 0
set_option maxRecDepth 10000

noncomputable section

namespace CharpenayZeroError.Core
/-!
  I. Конечное ядро Шлефли.
-/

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
    -(u 0 * v 0)
    + u 1 * v 1
    + u 2 * v 2
    + u 3 * v 3
    + u 4 * v 4
    + u 5 * v 5
    + u 6 * v 6

def R (x y : X) : ℤ :=
  lorentz (coord x) (coord y)

def B (x y : X) : Prop := R x y = -1

def S (x y : X) : Prop := R x y = 0

instance (x y : X) : Decidable (B x y) :=
  inferInstanceAs (Decidable (R x y = -1))

instance (x y : X) : Decidable (S x y) :=
  inferInstanceAs (Decidable (R x y = 0))

theorem lorentz_symm (u v : F → ℤ) :
    lorentz u v = lorentz v u := by
  unfold lorentz
  ring

theorem R_symm (x y : X) :
    R x y = R y x :=
  lorentz_symm _ _

theorem R_diag : ∀ x : X, R x x = 1 := by
  decide

theorem R_offdiag :
    ∀ x y : X, x ≠ y → R x y = 0 ∨ R x y = -1 := by
  decide

theorem S_irrefl (x : X) : ¬ S x x := by
  norm_num [S, R_diag]

theorem B_irrefl (x : X) : ¬ B x x := by
  norm_num [B, R_diag]

theorem S_symm (x y : X) : S x y ↔ S y x := by
  unfold S
  rw [R_symm x y]

theorem B_symm (x y : X) : B x y ↔ B y x := by
  unfold B
  rw [R_symm x y]

theorem complement (x y : X) (h : x ≠ y) :
    S x y ↔ ¬ B x y := by
  unfold S B
  rcases R_offdiag x y h with he | he <;> norm_num [he]

/-!
  Вычислимый конечный сумматор.
-/

def foldZ : (n : ℕ) → (Fin n → ℤ) → ℤ
  | 0, _ => 0
  | n + 1, f => f 0 + foldZ n (fun i => f i.succ)

theorem foldZ_eq (n : ℕ) (f : Fin n → ℤ) :
    foldZ n f = ∑ i, f i := by
  induction n with
  | zero =>
      simp [foldZ]
  | succ n ih =>
      rw [foldZ, Fin.sum_univ_succ, ih]

def sgn (i : F) : ℤ :=
  if i = 0 then -1 else 1

def d (i : F) : ℤ :=
  if i = 0 then -3 else 1

def e (i : F) : ℤ :=
  if i = 0 then 3 else 1

def deltaZ (i j : F) : ℤ :=
  if i = j then 1 else 0

theorem lorentz_factor (u v : F → ℤ) :
    lorentz u v =
      ∑ i : F, u i * (sgn i * v i) := by
  rw [← foldZ_eq]
  change lorentz u v =
    u 0 * ((-1) * v 0) +
      (u 1 * (1 * v 1) +
      (u 2 * (1 * v 2) +
      (u 3 * (1 * v 3) +
      (u 4 * (1 * v 4) +
      (u 5 * (1 * v 5) +
      (u 6 * (1 * v 6) + 0))))))
  unfold lorentz
  ring

/-!
  Малые сертификаты моментов.
-/

theorem moment_one_raw :
    ∀ a : F,
      foldZ 27 (fun x => sgn a * coord x a) =
        9 * d a := by
  decide

theorem moment_two_raw :
    ∀ a b : F,
      foldZ 27 (fun x =>
        (sgn a * coord x a) * coord x b) =
        6 * deltaZ a b + 5 * d a * e b := by
  decide

theorem affine_raw :
    ∀ x : X,
      foldZ 7 (fun a => coord x a * d a) = -1 := by
  decide

theorem dual_affine_raw :
    ∀ x : X,
      foldZ 7 (fun a =>
        e a * (sgn a * coord x a)) = -1 := by
  decide

theorem moment_one (a : F) :
    (∑ x : X, sgn a * coord x a) = 9 * d a := by
  rw [← foldZ_eq]
  exact moment_one_raw a

theorem moment_two (a b : F) :
    (∑ x : X, (sgn a * coord x a) * coord x b) =
      6 * deltaZ a b + 5 * d a * e b := by
  rw [← foldZ_eq]
  exact moment_two_raw a b

theorem affine (x : X) :
    (∑ a : F, coord x a * d a) = -1 := by
  rw [← foldZ_eq]
  exact affine_raw x

theorem dual_affine (x : X) :
    (∑ a : F, e a * (sgn a * coord x a)) = -1 := by
  rw [← foldZ_eq]
  exact dual_affine_raw x

theorem R_factor (x y : X) :
    R x y =
      ∑ a : F, coord x a * (sgn a * coord y a) :=
  lorentz_factor _ _

theorem R_rowsum (x : X) :
    (∑ y : X, R x y) = -9 := by
  calc
    (∑ y : X, R x y) =
        ∑ y : X, ∑ a : F,
          coord x a * (sgn a * coord y a) := by
            apply Finset.sum_congr rfl
            intro y _
            exact R_factor x y
    _ = ∑ a : F, ∑ y : X,
          coord x a * (sgn a * coord y a) := by
            rw [Finset.sum_comm]
    _ = ∑ a : F, coord x a * (9 * d a) := by
            apply Finset.sum_congr rfl
            intro a _
            rw [← Finset.mul_sum, moment_one]
    _ = 9 * ∑ a : F, coord x a * d a := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro a _
            ring
    _ = -9 := by
            rw [affine]
            norm_num

theorem R_times_coord (x : X) (b : F) :
    (∑ z : X, R x z * coord z b) =
      6 * coord x b - 5 * e b := by
  have h (a : F) :
      (∑ z : X,
        coord x a * (sgn a * coord z a) * coord z b) =
        coord x a * (6 * deltaZ a b + 5 * d a * e b) := by
    rw [← moment_two a b, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    ring
  have hd :
      (∑ a : F, coord x a * deltaZ a b) =
        coord x b := by
    simp [deltaZ, mul_ite]
  calc
    (∑ z : X, R x z * coord z b) =
        ∑ z : X, ∑ a : F,
          coord x a * (sgn a * coord z a) *
            coord z b := by
              apply Finset.sum_congr rfl
              intro z _
              rw [R_factor, Finset.sum_mul]
    _ = ∑ a : F, ∑ z : X,
          coord x a * (sgn a * coord z a) *
            coord z b := by
              rw [Finset.sum_comm]
    _ = ∑ a : F,
          coord x a *
            (6 * deltaZ a b + 5 * d a * e b) := by
              apply Finset.sum_congr rfl
              intro a _
              exact h a
    _ = 6 * (∑ a : F, coord x a * deltaZ a b) +
        5 * (∑ a : F, coord x a * d a) * e b := by
              simp only [Finset.mul_sum, Finset.sum_mul,
                ← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl
              intro a _
              ring
    _ = 6 * coord x b - 5 * e b := by
              rw [hd, affine]
              ring

/-! Центральное спектральное тождество R² = 6R + 5J. -/

theorem R_square (x y : X) :
    (∑ z : X, R x z * R z y) = 6 * R x y + 5 := by
  calc
    (∑ z : X, R x z * R z y) =
        ∑ z : X, ∑ a : F,
          (R x z * coord z a) * (sgn a * coord y a) := by
            apply Finset.sum_congr rfl
            intro z _
            rw [R_factor z y, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro a _
            ring
    _ = ∑ a : F,
          (6 * coord x a - 5 * e a) *
            (sgn a * coord y a) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro a _
            rw [← Finset.sum_mul, R_times_coord]
    _ = 6 * (∑ a : F,
          coord x a * (sgn a * coord y a)) -
        5 * (∑ a : F,
          e a * (sgn a * coord y a)) := by
            simp only [Finset.mul_sum,
              ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro a _
            ring
    _ = 6 * R x y + 5 := by
            rw [← R_factor, dual_affine]
            ring

/-!
  Явные независимые множества.
-/

abbrev Rel (V : Type) := V → V → Prop

def Independent {V : Type} {n : ℕ}
    (G : Rel V) (f : Fin n → V) : Prop :=
  Function.Injective f ∧
  ∀ i j, i ≠ j → ¬ G (f i) (f j)

def triple : Fin 3 → X := ![0, 22, 6]

def six (i : Fin 6) : X :=
  ⟨i.val, by omega⟩

theorem triple_independent :
    Independent S triple := by
  constructor
  · unfold Function.Injective
    decide
  · decide

theorem six_independent :
    Independent B six := by
  constructor
  · intro i j h
    apply Fin.ext
    exact congrArg (fun x : X => x.val) h
  · decide

def triples : Fin 9 → Fin 3 → X :=
  ![
    ![0,22,6],
    ![1,23,11],
    ![2,21,7],
    ![3,25,18],
    ![4,26,20],
    ![5,24,19],
    ![8,13,17],
    ![9,14,15],
    ![10,12,16]
  ]

theorem triples_cover :
    ∀ x : X, ∃ a : Fin 9, ∃ i : Fin 3,
      triples a i = x := by
  decide

theorem triples_disjoint :
    ∀ a b : Fin 9, ∀ i j : Fin 3,
      triples a i = triples b j → a = b ∧ i = j := by
  decide

theorem triples_independent :
    ∀ a : Fin 9, Independent S (triples a) := by
  have h :
      ∀ a : Fin 9, ∀ i j : Fin 3,
        i ≠ j → ¬ S (triples a i) (triples a j) := by
    decide
  intro a
  constructor
  · intro i j hij
    exact (triples_disjoint a a i j hij).2
  · exact h a

def Conf {V : Type} (G : Rel V) (x y : V) : Prop :=
  x = y ∨ G x y

def Strong {V W : Type} (G : Rel V) (H : Rel W) :
    Rel (V × W) :=
  fun x y =>
    x ≠ y ∧ Conf G x.1 y.1 ∧ Conf H x.2 y.2

def diagonal (x : X) : X × X := (x,x)

theorem diagonal_independent :
    Independent (Strong S B) diagonal := by
  constructor
  · intro i j h
    exact congrArg Prod.fst h
  · intro i j hij h
    have hs : S i j := Or.resolve_left h.2.1 hij
    have hb : B i j := Or.resolve_left h.2.2 hij
    exact (complement i j hij).mp hs hb

/-!
  II. Алгебра ранга.
-/

def Z (a : F) (x : X) : ℤ :=
  if a = 0 then
    if x = 0 ∨ x = 1 ∨ x = 6 then 1 else 0
  else
    if x.val + 1 = a.val then -1 else 0

theorem left_inverse_raw :
    ∀ a b : F,
      foldZ 27 (fun x => Z a x * coord x b) =
        deltaZ a b := by
  decide

theorem left_inverse (a b : F) :
    (∑ x : X, Z a x * coord x b) = deltaZ a b := by
  rw [← foldZ_eq]
  exact left_inverse_raw a b

theorem sign_square (a : F) :
    sgn a * sgn a = 1 := by
  unfold sgn
  split <;> norm_num

section Rank

variable (K : Type) [Field K]

def Umat : Matrix X F K :=
  Matrix.of fun x a => (coord x a : K)

def Vmat : Matrix F X K :=
  Matrix.of fun a x => ((sgn a * coord x a : ℤ) : K)

def Zmat : Matrix F X K :=
  Matrix.of fun a x => (Z a x : K)

def Wmat : Matrix X F K :=
  Matrix.of fun x a => ((Z a x * sgn a : ℤ) : K)

def Rmat : Matrix X X K :=
  Matrix.of fun x y => (R x y : K)

theorem matrix_factor :
    Rmat K = Umat K * Vmat K := by
  ext x y
  simp only [Rmat, Umat, Vmat, Matrix.of_apply,
    Matrix.mul_apply]
  rw [R_factor]
  simp only [Int.cast_sum, Int.cast_mul]

theorem matrix_left_inverse :
    Zmat K * Umat K = 1 := by
  ext a b
  simp only [Zmat, Umat, Matrix.of_apply,
    Matrix.mul_apply, Matrix.one_apply]
  have h := congrArg (fun z : ℤ => (z : K))
    (left_inverse a b)
  by_cases hab : a = b
  · simpa [deltaZ, hab] using h
  · simpa [deltaZ, hab] using h

theorem matrix_right_inverse :
    Vmat K * Wmat K = 1 := by
  ext a b
  simp only [Vmat, Wmat, Matrix.of_apply,
    Matrix.mul_apply, Matrix.one_apply]
  have h :
      (∑ x : X,
        (sgn a * coord x a) * (Z b x * sgn b)) =
      sgn a * deltaZ b a * sgn b := by
    rw [← left_inverse b a]
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have he :
      sgn a * deltaZ b a * sgn b = deltaZ a b := by
    by_cases hab : a = b
    · subst b
      simp [deltaZ, sign_square]
    · have hba : b ≠ a := Ne.symm hab
      simp [deltaZ, hab, hba]
  have h' := congrArg (fun z : ℤ => (z : K)) (h.trans he)
  by_cases hab : a = b
  · simpa [deltaZ, hab] using h'
  · simpa [deltaZ, hab] using h'

theorem rank_sandwich :
    Zmat K * Rmat K * Wmat K = 1 := by
  rw [matrix_factor, ← Matrix.mul_assoc,
    matrix_left_inverse, Matrix.one_mul,
    matrix_right_inverse]

theorem rank_seven :
    (Rmat K).rank = 7 := by
  have hupper : (Rmat K).rank ≤ 7 := by
    rw [matrix_factor]
    calc
      (Umat K * Vmat K).rank ≤ (Umat K).rank :=
        Matrix.rank_mul_le_left _ _
      _ ≤ Fintype.card F :=
        Matrix.rank_le_card_width _
      _ = 7 := by simp [F]
  have hlower : 7 ≤ (Rmat K).rank := by
    calc
      7 = (1 : Matrix F F K).rank := by
        simp [F]
      _ = (Zmat K * Rmat K * Wmat K).rank := by
        rw [rank_sandwich]
      _ ≤ (Zmat K * Rmat K).rank :=
        Matrix.rank_mul_le_left _ _
      _ ≤ (Rmat K).rank :=
        Matrix.rank_mul_le_right _ _
  exact le_antisymm hupper hlower

end Rank

/-!
  III. Символьное спектральное ядро.
-/

structure Alg where
  i : ℚ
  r : ℚ
  j : ℚ
deriving DecidableEq

def plus (a b : Alg) : Alg :=
  ⟨a.i + b.i, a.r + b.r, a.j + b.j⟩

def scale (c : ℚ) (a : Alg) : Alg :=
  ⟨c * a.i, c * a.r, c * a.j⟩

def times (a b : Alg) : Alg :=
  ⟨a.i * b.i,
   a.i * b.r + a.r * b.i + 6 * a.r * b.r,
   a.i * b.j + a.j * b.i + 5 * a.r * b.r
     - 9 * (a.r * b.j + a.j * b.r)
     + 27 * a.j * b.j⟩

def IdA : Alg := ⟨1,0,0⟩
def RA  : Alg := ⟨0,1,0⟩
def JA  : Alg := ⟨0,0,1⟩

def SA : Alg := ⟨-2,1,1⟩
def BA : Alg := ⟨1,-1,0⟩

def P0  : Alg := ⟨0,0,1/27⟩
def P6  : Alg := ⟨0,1/6,1/18⟩
def P20 : Alg := ⟨1,-1/6,-5/54⟩

def M1 : Alg := plus IdA (scale (1/2) SA)
def M2 : Alg := plus IdA (scale (1/5) BA)

theorem srg_S :
    times SA SA =
      plus (scale 8 IdA)
        (plus (scale 2 SA) (scale 8 JA)) := by
  norm_num [times, plus, scale, SA, IdA, JA]

theorem srg_B :
    times BA BA =
      plus (scale 5 IdA)
        (plus (scale (-4) BA) (scale 5 JA)) := by
  norm_num [times, plus, scale, BA, IdA, JA]

theorem regular_S :
    times SA JA = scale 16 JA := by
  norm_num [times, scale, SA, JA]

theorem regular_B :
    times BA JA = scale 10 JA := by
  norm_num [times, scale, BA, JA]

theorem projector_zero :
    times P0 P0 = P0 := by
  norm_num [times, P0]

theorem projector_six :
    times P6 P6 = P6 := by
  norm_num [times, P6]

theorem projector_twenty :
    times P20 P20 = P20 := by
  norm_num [times, P20]

theorem projectors_orthogonal :
    times P0 P6 = ⟨0,0,0⟩ ∧
    times P0 P20 = ⟨0,0,0⟩ ∧
    times P6 P20 = ⟨0,0,0⟩ := by
  norm_num [times, P0, P6, P20]

theorem projectors_complete :
    plus P0 (plus P6 P20) = IdA := by
  norm_num [plus, P0, P6, P20, IdA]

theorem spectrum_S :
    SA = plus (scale 16 P0)
      (plus (scale 4 P6) (scale (-2) P20)) := by
  norm_num [SA, plus, scale, P0, P6, P20]

theorem spectrum_B :
    BA = plus (scale 10 P0)
      (plus (scale (-5) P6) P20) := by
  norm_num [BA, plus, scale, P0, P6, P20]

theorem gram_one :
    M1 = plus (scale 9 P0) (scale 3 P6) := by
  norm_num [M1, plus, scale, IdA, SA, P0, P6]

theorem gram_two :
    M2 = plus (scale 3 P0) (scale (6/5) P20) := by
  norm_num [M2, plus, scale, IdA, BA, P0, P20]

theorem haemers_decomposition :
    RA = plus (scale (-9) P0) (scale 6 P6) := by
  norm_num [RA, plus, scale, P0, P6]

theorem gram_residual_one :
    scale 3 M1 = plus JA (scale 9 P6) := by
  norm_num [M1, plus, scale, IdA, SA, JA, P6]

theorem gram_residual_two :
    scale 9 M2 = plus JA (scale (54/5) P20) := by
  norm_num [M2, plus, scale, IdA, BA, JA, P20]

/-!
  Положительность симметричного идемпотента.
-/

theorem projector_psd
    {V : Type} [Fintype V]
    (P : V → V → ℝ)
    (hs : ∀ i j, P i j = P j i)
    (hp : ∀ i j, (∑ k, P i k * P k j) = P i j)
    (v : V → ℝ) :
    0 ≤ ∑ i, ∑ j, v i * P i j * v j := by
  have h :
      (∑ i, ∑ j, v i * P i j * v j) =
        ∑ k, (∑ i, v i * P i k) ^ 2 := by
    calc
      (∑ i, ∑ j, v i * P i j * v j) =
          ∑ i, ∑ j, ∑ k,
            (v i * P i k) * (v j * P j k) := by
              apply Finset.sum_congr rfl
              intro i _
              apply Finset.sum_congr rfl
              intro j _
              rw [← hp i j, Finset.mul_sum,
                Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro k _
              rw [hs k j]
              ring
      _ = ∑ i, ∑ k, ∑ j,
            (v i * P i k) * (v j * P j k) := by
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.sum_comm]
      _ = ∑ k, (∑ i, v i * P i k) ^ 2 := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro k _
              rw [pow_two, Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.mul_sum]
  rw [h]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-!
  IV. Взвешенный Бессель в бескорневой форме.
-/

def PSD {V : Type} (K : V → V → ℝ) : Prop :=
  ∀ (n : ℕ) (f : Fin n → V) (v : Fin n → ℝ),
    0 ≤ ∑ i, ∑ j, v i * K (f i) (f j) * v j

structure BesselCertificate {V : Type}
    (G : Rel V) (w : V → ℝ) where
  M : V → V → ℝ
  positive : ∀ x, 0 < w x
  diagonal : ∀ x, M x x = w x
  orthogonal :
    ∀ x y, x ≠ y → ¬ G x y → M x y = 0
  residual : PSD (fun x y => M x y - 1)

theorem weighted_bessel
    {V : Type} {G : Rel V} {w : V → ℝ}
    (C : BesselCertificate G w)
    {n : ℕ} (f : Fin n → V)
    (hf : Independent G f) :
    (∑ i, (w (f i))⁻¹) ≤ 1 := by
  let a : Fin n → ℝ := fun i => (w (f i))⁻¹
  let t : ℝ := ∑ i, a i
  have hdiag (i j : Fin n) :
      a i * C.M (f i) (f j) * a j =
        if i = j then a i else 0 := by
    by_cases hij : i = j
    · subst j
      have hw : w (f i) ≠ 0 := (C.positive (f i)).ne'
      simp [C.diagonal, a, hw]
    · have hz : C.M (f i) (f j) = 0 :=
        C.orthogonal (f i) (f j) (hf.1.ne hij)
          (hf.2 i j hij)
      simp [hij, hz]
  have hdiagSum (i : Fin n) :
      (∑ j, a i * C.M (f i) (f j) * a j) = a i := by
    simp [hdiag]
  have hprod :
      (∑ i, ∑ j, a i * a j) = t ^ 2 := by
    dsimp only [t]
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
  have hn := C.residual n f a
  have he :
      (∑ i, ∑ j,
        a i * (C.M (f i) (f j) - 1) * a j) =
        t - t ^ 2 := by
    calc
      _ = ∑ i, ∑ j,
          (a i * C.M (f i) (f j) * a j -
            a i * a j) := by
              apply Finset.sum_congr rfl
              intro i _
              apply Finset.sum_congr rfl
              intro j _
              ring
      _ = t - t ^ 2 := by
              simp only [Finset.sum_sub_distrib]
              rw [hprod]
              simp only [hdiagSum, t]
  change 0 ≤ ∑ i, ∑ j,
    a i * (C.M (f i) (f j) - 1) * a j at hn
  rw [he] at hn
  change t ≤ 1
  linear_combination hn + sq_nonneg (t - 1)

theorem constant_bessel
    {V : Type} {G : Rel V}
    {c : ℝ} (hc : 0 < c)
    (C : BesselCertificate G (fun _ => c))
    {n : ℕ} (f : Fin n → V)
    (hf : Independent G f) :
    (n : ℝ) ≤ c := by
  have h := weighted_bessel C f hf
  change (∑ _i : Fin n, c⁻¹) ≤ 1 at h
  simp only [Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h
  rw [← div_eq_mul_inv] at h
  exact (div_le_one hc).mp h

/-!
  Тензорное произведение Gram-представлений.
-/

def dot {D : Type} [Fintype D] (u v : D → ℝ) : ℝ :=
  ∑ i, u i * v i

def tensor {D E : Type} (u : D → ℝ) (v : E → ℝ) :
    D × E → ℝ :=
  fun z => u z.1 * v z.2

theorem tensor_dot
    {D E : Type} [Fintype D] [Fintype E]
    (u u' : D → ℝ) (v v' : E → ℝ) :
    dot (tensor u v) (tensor u' v') =
      dot u u' * dot v v' := by
  unfold dot tensor
  rw [Fintype.sum_prod_type]
  change (∑ i : D, ∑ j : E,
    (u i * v j) * (u' i * v' j)) =
    (∑ i : D, u i * u' i) * (∑ j : E, v j * v' j)
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

structure GramRep {V D : Type} [Fintype D]
    (G : Rel V) (w : V → ℝ) where
  u : V → D → ℝ
  handle : D
  handle_one : ∀ x, u x handle = 1
  norm : ∀ x, dot (u x) (u x) = w x
  orth :
    ∀ x y, ¬ Conf G x y → dot (u x) (u y) = 0

def tensorRep
    {V W D E : Type}
    [Fintype D] [Fintype E]
    {G : Rel V} {H : Rel W}
    {a : V → ℝ} {b : W → ℝ}
    (A : GramRep (D := D) G a)
    (B' : GramRep (D := E) H b) :
    GramRep (D := D × E) (Strong G H)
      (fun z => a z.1 * b z.2) where
  u := fun z => tensor (A.u z.1) (B'.u z.2)
  handle := (A.handle, B'.handle)
  handle_one := by
    intro z
    simp [tensor, A.handle_one, B'.handle_one]
  norm := by
    intro z
    rw [tensor_dot, A.norm, B'.norm]
  orth := by
    intro x y h
    rw [tensor_dot]
    by_cases hx : Conf G x.1 y.1
    · have hy : ¬ Conf H x.2 y.2 := by
        intro hy
        apply h
        by_cases he : x = y
        · exact Or.inl he
        · exact Or.inr ⟨he,hx,hy⟩
      rw [B'.orth _ _ hy, mul_zero]
    · rw [A.orth _ _ hx, zero_mul]

/-!
  V. Конечная логика двойного раздутия.
-/

def Apart {V : Type} (G : Rel V) (x y : V) : Prop :=
  x ≠ y ∧ ¬ G x y

def JoinApart {V W : Type} (G : Rel V) :
    V ⊕ W → V ⊕ W → Prop
  | .inl x, .inl y => Apart G x y
  | .inr x, .inr y => x ≠ y
  | _, _ => False

def fill {V W : Type}
    (z : V ⊕ W) (a : V) (b : W) : V × W :=
  match z with
  | .inl x => (x,b)
  | .inr y => (a,y)

theorem fill_preserves
    {V W : Type} (G : Rel V)
    (x y : V ⊕ W) (a a' : V) (b b' : W)
    (h : JoinApart G x y) :
    Apart G (fill x a b).1 (fill y a' b').1 ∨
      (fill x a b).2 ≠ (fill y a' b').2 := by
  cases x with
  | inl x =>
      cases y with
      | inl y => exact Or.inl h
      | inr y => exact False.elim h
  | inr x =>
      cases y with
      | inl y => exact False.elim h
      | inr y => exact Or.inr h

theorem fill_ne
    {V W : Type} (G : Rel V)
    (x y : V ⊕ W) (a a' : V) (b b' : W)
    (h : JoinApart G x y) :
    fill x a b ≠ fill y a' b' := by
  intro he
  rcases fill_preserves G x y a a' b b' h with hA | hB
  · exact hA.1 (congrArg Prod.fst he)
  · exact hB (congrArg Prod.snd he)

/-!
  Инъективность совместного раздутия.
-/

theorem blowup_injective
    {I A D T V W : Type}
    (G : Rel V)
    (word : I → T → V ⊕ W)
    (fa : I → A → T → V)
    (fb : I → D → T → W)
    (sep : ∀ i j, i ≠ j →
      ∃ t, JoinApart G (word i t) (word j t))
    (recoverA : ∀ i a a', a ≠ a' →
      ∃ t y, word i t = Sum.inr y ∧
        fa i a t ≠ fa i a' t)
    (recoverB : ∀ i b b', b ≠ b' →
      ∃ t x, word i t = Sum.inl x ∧
        fb i b t ≠ fb i b' t) :
    Function.Injective
      (fun p : I × A × D =>
        fun t => fill (word p.1 t)
          (fa p.1 p.2.1 t) (fb p.1 p.2.2 t)) := by
  rintro ⟨i,a,b⟩ ⟨j,a',b'⟩ he
  have hij : i = j := by
    by_contra h
    obtain ⟨t,ht⟩ := sep i j h
    exact fill_ne G
      (word i t) (word j t)
      (fa i a t) (fa j a' t)
      (fb i b t) (fb j b' t)
      ht (congrFun he t)
  subst j
  have ha : a = a' := by
    by_contra h
    obtain ⟨t,y,hy,ht⟩ := recoverA i a a' h
    have hh := congrArg Prod.fst (congrFun he t)
    simp [hy, fill] at hh
    exact ht hh
  have hb : b = b' := by
    by_contra h
    obtain ⟨t,x,hx,ht⟩ := recoverB i b b' h
    have hh := congrArg Prod.snd (congrFun he t)
    simp [hx, fill] at hh
    exact ht hh
  subst a'
  subst b'
  rfl

theorem blowup_card
    {I A D C Y : Type}
    [Fintype I] [Fintype A] [Fintype D]
    [Fintype C] [Fintype Y]
    (phi : I × A × D → C × Y)
    (hinj : Function.Injective phi) :
    Fintype.card I * Fintype.card A * Fintype.card D ≤
      Fintype.card C * Fintype.card Y := by
  have h := Fintype.card_le_of_injective phi hinj
  simpa [Fintype.card_prod, Nat.mul_assoc] using h

theorem stabilized_lengths (n k : ℕ) :
    n ≤ n + k ∧ n ≤ n + (n-k) := by
  omega

theorem join_cancellation
    (r a b g err : ℝ)
    (h :
      r + (2-g) * a + (1+g) * b ≤
        2*a + 2*b + err) :
    r ≤ g*a + (1-g)*b + err := by
  linear_combination h

theorem remove_error
    (x y : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → x ≤ y + ε) :
    x ≤ y := by
  by_contra hxy
  have hpos : 0 < (x-y)/2 := by linarith
  have hh := h ((x-y)/2) hpos
  linarith

theorem join_splitting_from_estimates
    (r a b g : ℝ)
    (lower : g*a + (1-g)*b ≤ r)
    (upper : ∀ ε : ℝ, 0 < ε →
      r + (2-g)*a + (1+g)*b ≤ 2*a + 2*b + ε) :
    r = g*a + (1-g)*b := by
  apply le_antisymm
  · apply remove_error
    intro ε hε
    exact join_cancellation r a b g ε (upper ε hε)
  · exact lower

/-!
  VI. TV-контроль при распрямлении.
-/

def TV {V : Type} [Fintype V]
    (p q : V → ℝ) : ℝ :=
  (∑ x, |p x - q x|) / 2

def leftMarginal {V W : Type} [Fintype W]
    (p : V × W → ℝ) (x : V) : ℝ :=
  ∑ y, p (x,y)

def rightMarginal {V W : Type} [Fintype V]
    (p : V × W → ℝ) (y : W) : ℝ :=
  ∑ x, p (x,y)

theorem TV_left
    {V W : Type} [Fintype V] [Fintype W]
    (p q : V × W → ℝ) :
    TV (leftMarginal p) (leftMarginal q) ≤ TV p q := by
  unfold TV leftMarginal
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro x _
  rw [← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

theorem TV_right
    {V W : Type} [Fintype V] [Fintype W]
    (p q : V × W → ℝ) :
    TV (rightMarginal p) (rightMarginal q) ≤ TV p q := by
  unfold TV rightMarginal
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_le_sum
  intro y _
  rw [← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

def flatten {V : Type} [Fintype V]
    (p : V × V → ℝ) (x : V) : ℝ :=
  (leftMarginal p x + rightMarginal p x) / 2

theorem TV_flatten
    {V : Type} [Fintype V]
    (p q : V × V → ℝ) :
    TV (flatten p) (flatten q) ≤ TV p q := by
  have h₁ := TV_left p q
  have h₂ := TV_right p q
  have h :
      TV (flatten p) (flatten q) ≤
        (TV (leftMarginal p) (leftMarginal q) +
          TV (rightMarginal p) (rightMarginal q)) / 2 := by
    unfold TV flatten
    have hpoint (x : V) :
        |(leftMarginal p x + rightMarginal p x) / 2 -
          (leftMarginal q x + rightMarginal q x) / 2| ≤
        (|leftMarginal p x - leftMarginal q x| +
          |rightMarginal p x - rightMarginal q x|) / 2 := by
      rw [show
        (leftMarginal p x + rightMarginal p x) / 2 -
          (leftMarginal q x + rightMarginal q x) / 2 =
        ((leftMarginal p x - leftMarginal q x) +
         (rightMarginal p x - rightMarginal q x)) / 2 by ring]
      rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact div_le_div_of_nonneg_right
        (abs_add_le _ _) (by norm_num)
    have hs := Finset.sum_le_sum
      (s := Finset.univ) (fun x _ => hpoint x)
    rw [← Finset.sum_div, Finset.sum_add_distrib] at hs
    linarith only [hs]
  linarith only [h, h₁, h₂]

/-!
  VII. Гиперграф достаточности.
-/

namespace Helly

/-!
  Существование подмножества заданной мощности.
  Доказательство индукцией по требуемой мощности.
-/

private theorem subset_of_size
    {α : Type} [DecidableEq α]
    (s : Finset α) {k : ℕ} (h : k ≤ s.card) :
    ∃ t : Finset α, t ⊆ s ∧ t.card = k := by
  induction k generalizing s with
  | zero =>
      exact ⟨∅, Finset.empty_subset s, by simp⟩
  | succ k ih =>
      have hs : 0 < s.card := by omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hs
      have hk : k ≤ (s.erase x).card := by
        rw [Finset.card_erase_of_mem hx]
        omega
      obtain ⟨t, ht, hcard⟩ := ih (s.erase x) hk
      have hxt : x ∉ t := by
        intro hmem
        exact (Finset.mem_erase.mp (ht hmem)).1 rfl
      refine ⟨insert x t, ?_, ?_⟩
      · intro y hy
        rcases Finset.mem_insert.mp hy with he | hy'
        · subst y
          exact hx
        · exact (Finset.mem_erase.mp (ht hy')).2
      · simp [hxt, hcard]

variable {V : Type} [Fintype V] [DecidableEq V]

def Covers (k : ℕ) (T : Finset V) : Prop :=
  ∀ X : Finset V, X.card = k →
    ∃ i ∈ T, i ∉ X

theorem pair_blind
    (k : ℕ) (hV : Fintype.card V = 2*k+1)
    (X Y : Finset V)
    (hX : X.card = k) (hY : Y.card = k) :
    ∃ i : V, i ∉ X ∧ i ∉ Y := by
  by_contra h
  have hu : X ∪ Y = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    by_contra hi
    have hx : i ∉ X := fun hx =>
      hi (Finset.mem_union.mpr (Or.inl hx))
    have hy : i ∉ Y := fun hy =>
      hi (Finset.mem_union.mpr (Or.inr hy))
    exact h ⟨i,hx,hy⟩
  have hc := Finset.card_union_le X Y
  rw [hu, Finset.card_univ, hV, hX, hY] at hc
  omega

omit [Fintype V] in
theorem covers_of_card
    (k : ℕ) (T : Finset V)
    (hT : k < T.card) :
    Covers k T := by
  intro X hX
  by_contra h
  have hs : T ⊆ X := by
    intro i hi
    by_contra hn
    exact h ⟨i,hi,hn⟩
  have hc := Finset.card_le_card hs
  omega

theorem card_of_covers
    (k : ℕ) (hk : k ≤ Fintype.card V)
    (T : Finset V) (hT : Covers k T) :
    k < T.card := by
  by_contra h
  have ht : T.card ≤ k := by omega
  have hcard :
      k - T.card ≤ ((Finset.univ : Finset V) \ T).card := by
    rw [Finset.card_sdiff_of_subset
      (Finset.subset_univ T), Finset.card_univ]
    omega
  obtain ⟨U, hU, hu⟩ :=
    subset_of_size ((Finset.univ : Finset V) \ T) hcard
  have hd : Disjoint T U := by
    apply Finset.disjoint_left.mpr
    intro i hi hi'
    exact (Finset.mem_sdiff.mp (hU hi')).2 hi
  have hc : (T ∪ U).card = k := by
    rw [Finset.card_union_of_disjoint hd, hu]
    omega
  obtain ⟨i,hi,hni⟩ := hT (T ∪ U) hc
  exact hni (Finset.mem_union.mpr (Or.inl hi))

theorem chromatic_exact
    (k : ℕ) (hV : Fintype.card V = 2*k+1) :
    (∃ T : Finset V, Covers k T ∧ T.card = k+1) ∧
    (∀ T : Finset V, Covers k T → k+1 ≤ T.card) := by
  constructor
  · have hk : k+1 ≤ (Finset.univ : Finset V).card := by
      rw [Finset.card_univ, hV]
      omega
    obtain ⟨T, _, hT⟩ :=
      subset_of_size (Finset.univ : Finset V) hk
    exact ⟨T, covers_of_card k T (by omega), hT⟩
  · intro T hT
    have hc := card_of_covers k (by omega) T hT
    omega

theorem fractional_ratio
    (k : ℕ) :
    1 ≤ ((2:ℝ)*k+1)/(k+1) ∧
    ((2:ℝ)*k+1)/(k+1) < 2 := by
  have hp : 0 < (k:ℝ)+1 := by positivity
  constructor
  · rw [le_div_iff₀ hp]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  · rw [div_lt_iff₀ hp]
    linarith

theorem fractional_ratio_strict
    (k : ℕ) (hk : 0 < k) :
    1 < ((2:ℝ)*k+1)/(k+1) := by
  have hp : 0 < (k:ℝ)+1 := by positivity
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  rw [lt_div_iff₀ hp]
  linarith

theorem fractional_rate_lt_one
    (k : ℕ) :
    Real.log (((2:ℝ)*k+1)/(k+1)) / Real.log 2 < 1 := by
  have h := fractional_ratio k
  have hp : 0 < Real.log 2 :=
    Real.log_pos (by norm_num)
  rw [div_lt_iff₀ hp, one_mul]
  exact Real.log_lt_log (by linarith [h.1]) h.2

theorem triple_count_k3 :
    (7 : ℕ)*15 + 21*5*6 + 21*10 = 945 := by
  norm_num

end Helly

/-!
  VIII. Алгебра максимизаторов OQ1.
-/

def Peak {T : Type} (f : T → ℝ) (x : T) : Prop :=
  ∀ y, f y ≤ f x

def Peaks {T : Type} (f : T → ℝ) : Set T :=
  {x | Peak f x}

def Envelope {T : Type}
    (f mass : T → ℝ) (a b : ℝ) : Prop :=
  ∀ x, f x ≤ mass x * a + (1-mass x) * b

theorem peak_left
    {T : Type} (f mass : T → ℝ)
    (a b : ℝ)
    (hm : ∀ x, 0 ≤ mass x ∧ mass x ≤ 1)
    (hu : Envelope f mass a b)
    (hab : b < a)
    (attain : ∃ z, a ≤ f z)
    (x : T) (hx : Peak f x) :
    mass x = 1 := by
  obtain ⟨z,hz⟩ := attain
  have hp : f z ≤ f x := hx z
  have he := hu x
  have hm₁ : mass x ≤ 1 := (hm x).2
  by_contra h
  have ht : mass x < 1 :=
    lt_of_le_of_ne hm₁ h
  have ht' : 0 < (1 - mass x) * (a - b) :=
    mul_pos (sub_pos.mpr ht) (sub_pos.mpr hab)
  have hlt : mass x * a + (1 - mass x) * b < a := by
    linear_combination ht'
  exact (not_lt_of_ge ((hz.trans hp).trans he)) hlt

theorem peak_right
    {T : Type} (f mass : T → ℝ)
    (a b : ℝ)
    (hm : ∀ x, 0 ≤ mass x ∧ mass x ≤ 1)
    (hu : Envelope f mass a b)
    (hab : a < b)
    (attain : ∃ z, b ≤ f z)
    (x : T) (hx : Peak f x) :
    mass x = 0 := by
  obtain ⟨z,hz⟩ := attain
  have hp : f z ≤ f x := hx z
  have he := hu x
  have hm₀ : 0 ≤ mass x := (hm x).1
  by_contra h
  have ht : 0 < mass x :=
    lt_of_le_of_ne hm₀ (Ne.symm h)
  have ht' : 0 < mass x * (b - a) :=
    mul_pos ht (sub_pos.mpr hab)
  have hlt : mass x * a + (1 - mass x) * b < b := by
    linear_combination ht'
  exact (not_lt_of_ge ((hz.trans hp).trans he)) hlt

theorem opposite_peaks
    {T : Type}
    (f g mass : T → ℝ)
    (a b c : ℝ)
    (hm : ∀ x, 0 ≤ mass x ∧ mass x ≤ 1)
    (hf : Envelope f mass a b)
    (hg : Envelope g mass c b)
    (hba : b < a) (hcb : c < b)
    (af : ∃ z, a ≤ f z)
    (ag : ∃ z, b ≤ g z) :
    Disjoint (Peaks f) (Peaks g) := by
  rw [Set.disjoint_left]
  intro x hx hy
  have h₁ := peak_left f mass a b hm hf hba af x hx
  have h₂ := peak_right g mass c b hm hg hcb ag x hy
  linarith

theorem no_reconstruction
    {A T : Type}
    (p q : Set A) (f g : Set T)
    (hpq : p = q)
    (hd : Disjoint f g)
    (hne : f.Nonempty) :
    ¬ ∃ Ψ : Set A → Set T, Ψ p = f ∧ Ψ q = g := by
  rintro ⟨Ψ,hf,hg⟩
  have he : f = g := by
    rw [← hf, ← hg, hpq]
  obtain ⟨x,hx⟩ := hne
  have hx' : x ∈ g := by
    rw [← he]
    exact hx
  exact Set.disjoint_left.mp hd hx hx'

theorem equal_weight_line
    {T : Type}
    (f mass : T → ℝ) (z : ℝ → T) (a : ℝ)
    (hu : Envelope f mass a a)
    (h₀ : a ≤ f (z 0))
    (h₁ : a ≤ f (z 1))
    (hc : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      t * f (z 1) + (1-t) * f (z 0) ≤ f (z t))
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Peak f (z t) ∧ f (z t) = a := by
  have hl := hc t ht ht'
  have hA := mul_le_mul_of_nonneg_left h₁ ht
  have hB := mul_le_mul_of_nonneg_left h₀
    (sub_nonneg.mpr ht')
  have hlower : a ≤ f (z t) := by
    linear_combination hA + hB + hl
  have hall (x : T) : f x ≤ a := by
    have h := hu x
    linear_combination h
  exact ⟨fun x => le_trans (hall x) hlower,
    le_antisymm (hall _) hlower⟩

/-!
  IX. Логарифмические константы и дефекты OQ2.
-/

def bits (x : ℝ) : ℝ := Real.log x / Real.log 2

theorem bits_strict {x y : ℝ}
    (hx : 0 < x) (hxy : x < y) :
    bits x < bits y := by
  unfold bits
  exact div_lt_div_of_pos_right
    (Real.log_lt_log hx hxy)
    (Real.log_pos (by norm_num))

theorem bits_mul {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    bits (x*y) = bits x + bits y := by
  unfold bits
  rw [Real.log_mul hx.ne' hy.ne']
  ring

theorem bits_div {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    bits (x/y) = bits x - bits y := by
  unfold bits
  rw [Real.log_div hx.ne' hy.ne']
  ring

theorem bits_pow (x : ℝ) (n : ℕ) :
    bits (x^n) = (n:ℝ) * bits x := by
  unfold bits
  rw [Real.log_pow]
  ring

def L : ℝ := bits (9/7)

theorem L_pos : 0 < L := by
  unfold L bits
  exact div_pos
    (Real.log_pos (by norm_num))
    (Real.log_pos (by norm_num))

theorem weights_62 :
    bits 21 < bits 24 ∧ bits 24 < bits 27 := by
  constructor <;> apply bits_strict <;> norm_num

theorem weights_63 :
    bits 21 < bits 27 ∧
    bits 3 + bits 9 = bits 27 := by
  constructor
  · apply bits_strict <;> norm_num
  · rw [← bits_mul (by norm_num : (0:ℝ) < 3)
      (by norm_num : (0:ℝ) < 9)]
    norm_num

theorem weights_74 :
    bits 27 < bits 100 ∧
    bits 30 < bits 100 ∧
    bits 90 < bits 100 := by
  refine ⟨?_,?_,?_⟩ <;> apply bits_strict <;> norm_num

theorem sinergy_identity :
    bits 27 - bits 3 - bits 7 = L := by
  have h := weights_63.2
  unfold L
  rw [bits_div (by norm_num : (0:ℝ) < 9)
    (by norm_num : (0:ℝ) < 7)]
  linarith

theorem strict_square_gap
    (γ : ℝ) (hγ : 0 < γ) (hγ' : γ < 1) :
    0 < γ^2 * L ∧ γ^2 * L < γ * L := by
  constructor
  · exact mul_pos (sq_pos_of_pos hγ) L_pos
  · have h := mul_pos (mul_pos hγ
      (sub_pos.mpr hγ')) L_pos
    linear_combination h

theorem defect_R1
    (γ a b joint : ℝ)
    (hγ : 0 < γ) (hγ' : γ < 1)
    (ha : a ≤ γ * bits 3 + (1-γ) * bits 10)
    (hb : b ≤ γ * bits 7 + (1-γ) * bits 10)
    (hj : γ * bits 27 + (1-γ) * bits 100 ≤ joint) :
    γ * L ≤ joint - a - b ∧
    γ^2 * L < joint - a - b := by
  have h100 : bits 100 = bits 10 + bits 10 := by
    rw [← bits_mul (by norm_num : (0:ℝ) < 10)
      (by norm_num : (0:ℝ) < 10)]
    norm_num
  rw [h100] at hj
  have hg : γ * (bits 27 - bits 3 - bits 7) = γ * L :=
    congrArg (fun z : ℝ => γ*z) sinergy_identity
  have hmain : γ * L ≤ joint - a - b := by
    linear_combination ha + hb + hj - hg
  exact ⟨hmain,
    lt_of_lt_of_le (strict_square_gap γ hγ hγ').2 hmain⟩

theorem rational_R2_certificate :
    (3:ℝ) * (3/2)^2 < (9/7)^8 := by
  norm_num

theorem logarithmic_R2_certificate :
    bits 3 + 2 * bits (3/2) < 8 * L := by
  have h := bits_strict
    (by norm_num : (0:ℝ) < 3 * (3/2)^2)
    rational_R2_certificate
  rw [bits_mul
      (by norm_num : (0:ℝ) < 3)
      (by norm_num : (0:ℝ) < (3/2)^2),
    bits_pow, bits_pow] at h
  unfold L
  norm_num at h
  exact h

def skew (γ : ℝ) : ℝ := (1-γ)/8

theorem skew_range
    (γ : ℝ) (hγ : 0 < γ) (hγ' : γ < 1) :
    0 < skew γ ∧ skew γ < 1/8 := by
  unfold skew
  constructor <;> linarith

theorem skew_gap
    (γ : ℝ) (hγ : 0 < γ) (hγ' : γ < 1) :
    γ^2 * L <
      γ * (L - skew γ * bits 3 -
        2 * skew γ * (1-skew γ) * bits (3/2)) := by
  have he := (skew_range γ hγ hγ').1
  have hlog : 0 < bits (3/2) := by
    unfold bits
    exact div_pos (Real.log_pos (by norm_num))
      (Real.log_pos (by norm_num))
  have hc := mul_lt_mul_of_pos_left
    logarithmic_R2_certificate he
  have hsq := mul_nonneg (sq_nonneg (skew γ)) hlog.le
  have heq : 8 * skew γ = 1-γ := by
    unfold skew
    ring
  have heq' : 8 * skew γ * L = (1-γ) * L :=
    congrArg (fun t : ℝ => t * L) heq
  have hinner :
      γ * L <
        L - skew γ * bits 3 -
          2 * skew γ * (1-skew γ) * bits (3/2) := by
    linear_combination hc + 2 * hsq + heq'
  rw [pow_two, mul_assoc γ γ L]
  exact mul_lt_mul_of_pos_left hinner hγ

theorem defect_R2
    (γ a b joint : ℝ)
    (hγ : 0 < γ) (hγ' : γ < 1)
    (h :
      γ * (L - skew γ * bits 3 -
        2 * skew γ * (1-skew γ) * bits (3/2))
        ≤ joint - a - b) :
    0 < γ^2 * L ∧ γ^2 * L < joint - a - b := by
  exact ⟨(strict_square_gap γ hγ hγ').1,
    lt_of_lt_of_le (skew_gap γ hγ hγ') h⟩

theorem marton_sign
    (h₁ h₂ c₁ c₂ joint δ : ℝ)
    (h : δ ≤ joint - c₁ - c₂) :
    h₁ + h₂ - joint ≤ (h₁-c₁) + (h₂-c₂) - δ := by
  linarith

theorem open_gap
    {T : Type} [TopologicalSpace T]
    (f : T → ℝ) (hf : Continuous f)
    (δ : ℝ) (x : T) (hx : δ < f x) :
    ∃ U : Set T, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, δ < f y := by
  exact ⟨{y | δ < f y},
    isOpen_lt continuous_const hf, hx,
    fun _ hy => hy⟩

/-!
  X. Точные контрпримеры к численным
  и кванторным утверждениям.
-/

theorem diagonal_not_uniform :
    (1:ℚ)/27 ≠ 1/729 := by
  norm_num

theorem diagonal_TV :
    ((27:ℚ) * (1/27 - 1/729) +
      (729-27) * (1/729)) / 2 = 26/27 := by
  norm_num

theorem alphabet_mismatch :
    (27:ℕ) + 8 ≠ 7 + 8 := by
  norm_num

theorem corrected_alphabet :
    (21:ℕ) + 6 + 8 = 27 + 8 ∧
    (21:ℕ) + 6 + 9 = 27 + 9 := by
  norm_num

theorem linfty_counterexample :
    (1:ℚ)/144 ≤ 17/2400 ∧
    2*(17/2400 : ℚ) < 5/144 := by
  norm_num

theorem linfty_micro_corrected :
    (1:ℚ)/5 - 1/25 = 4/25 ∧
    (6:ℚ)/10 - 1/5 = 2/5 ∧
    2*(4/25 : ℚ) < 2/5 := by
  norm_num

theorem tail_counterexample :
    (0:ℚ) < 1 + 0 := by
  norm_num

theorem vertex_counts :
    (27:ℕ) + 8 + 27 = 62 ∧
    27 + (27+9) = 63 ∧
    2*(27+10) = 74 ∧
    27+27+13 = 67 := by
  norm_num

/-!
  XI. Прозрачный внешний контракт.

  Предельные результаты требуют явного аргумента
  соответствующей структуры.
-/

def IsProbability {V : Type} [Fintype V]
    (p : V → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

def FullSupport {V : Type} (p : V → ℝ) : Prop :=
  ∀ x, 0 < p x

def productLaw {V W : Type}
    (p : V → ℝ) (q : W → ℝ) : V × W → ℝ :=
  fun z => p z.1 * q z.2

def mixture {V : Type}
    (t : ℝ) (p q : V → ℝ) : V → ℝ :=
  fun x => t*p x + (1-t)*q x

def joinLaw {V W : Type}
    (t : ℝ) (p : V → ℝ) (q : W → ℝ) :
    V ⊕ W → ℝ
  | .inl x => t*p x
  | .inr y => (1-t)*q y

theorem joinLaw_full
    {V W : Type} (t : ℝ)
    (ht : 0 < t) (ht' : t < 1)
    (p : V → ℝ) (q : W → ℝ)
    (hp : FullSupport p) (hq : FullSupport q) :
    FullSupport (joinLaw t p q) := by
  intro z
  cases z with
  | inl x => exact mul_pos ht (hp x)
  | inr y => exact mul_pos (sub_pos.mpr ht') (hq y)

theorem productLaw_full
    {V W : Type}
    (p : V → ℝ) (q : W → ℝ)
    (hp : FullSupport p) (hq : FullSupport q) :
    FullSupport (productLaw p q) := by
  intro z
  exact mul_pos (hp z.1) (hq z.2)

theorem productLaw_left
    {V W : Type} [Fintype W]
    (p : V → ℝ) (q : W → ℝ)
    (hq : IsProbability q) :
    leftMarginal (productLaw p q) = p := by
  funext x
  change (∑ y : W, p x * q y) = p x
  rw [← Finset.mul_sum, hq.2, mul_one]

theorem productLaw_right
    {V W : Type} [Fintype V]
    (p : V → ℝ) (q : W → ℝ)
    (hp : IsProbability p) :
    rightMarginal (productLaw p q) = q := by
  funext y
  change (∑ x : V, p x * q y) = q y
  rw [← Finset.sum_mul, hp.2, one_mul]

theorem productLaw_probability
    {V W : Type} [Fintype V] [Fintype W]
    (p : V → ℝ) (q : W → ℝ)
    (hp : IsProbability p) (hq : IsProbability q) :
    IsProbability (productLaw p q) := by
  constructor
  · intro z
    exact mul_nonneg (hp.1 z.1) (hq.1 z.2)
  · rw [Fintype.sum_prod_type]
    change (∑ x : V, leftMarginal (productLaw p q) x) = 1
    rw [productLaw_left p q hq]
    exact hp.2

def empirical {V : Type} [DecidableEq V]
    {n : ℕ} (w : Fin n → V) (x : V) : ℝ :=
  ((Finset.univ.filter (fun i => w i = x)).card : ℝ) / n

def Typical {V : Type} [Fintype V] [DecidableEq V]
    {n : ℕ} (p : V → ℝ) (ε : ℝ)
    (w : Fin n → V) : Prop :=
  TV (empirical w) p ≤ ε

def WordApart {V : Type} {n : ℕ}
    (G : Rel V) (u v : Fin n → V) : Prop :=
  ∃ i, Apart G (u i) (v i)

def AdmissibleCode
    {V : Type} [Fintype V] [DecidableEq V]
    (G : Rel V) (p : V → ℝ)
    (ε : ℝ) (n : ℕ)
    (C : Finset (Fin n → V)) : Prop :=
  (∀ w ∈ C, Typical p ε w) ∧
  ∀ u ∈ C, ∀ v ∈ C, u ≠ v → WordApart G u v

def alphaTypical
    {V : Type} [Fintype V] [DecidableEq V]
    (G : Rel V) (p : V → ℝ)
    (ε : ℝ) (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ C : Finset (Fin n → V),
    AdmissibleCode G p ε n C ∧ C.card = m}

def blockRate
    {V : Type} [Fintype V] [DecidableEq V]
    (G : Rel V) (p : V → ℝ)
    (ε : ℝ) (n : ℕ) : ℝ :=
  bits (alphaTypical G p ε n : ℝ) / n

def capacity
    {V : Type} [Fintype V] [DecidableEq V]
    (G : Rel V) (p : V → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ ε : ℝ, 0 < ε ∧
    r = Filter.limsup (blockRate G p ε) Filter.atTop}

def entropy {V : Type} [Fintype V]
    (p : V → ℝ) : ℝ :=
  -(∑ x, p x * bits (p x))

def marton
    {V : Type} [Fintype V] [DecidableEq V]
    (G : Rel V) (p : V → ℝ) : ℝ :=
  entropy p - capacity G p

structure TailFekete
    {V : Type} [Fintype V] [DecidableEq V]
    (G : Rel V) (p : V → ℝ) : Prop where
  eventual_positive :
    ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, 0 < alphaTypical G p ε n
  convergence :
    ∀ ε : ℝ, 0 < ε →
      ∃ r : ℝ, Filter.Tendsto
        (blockRate G p ε) Filter.atTop (nhds r)

structure MixingBridge
    {V W : Type}
    [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (G : Rel V) (H : Rel W) : Prop where
  permutation_estimate :
    ∀ (p : V → ℝ) (q : W → ℝ)
      (r : V × W → ℝ),
      IsProbability p →
      IsProbability q →
      IsProbability r →
      leftMarginal r = p →
      rightMarginal r = q →
      ∀ ε : ℝ, 0 < ε →
        capacity (Strong G H) r ≤
          capacity (Strong G H) (productLaw p q) + ε

theorem mixing_max
    {V W : Type}
    [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    {G : Rel V} {H : Rel W}
    (bridge : MixingBridge G H)
    (p : V → ℝ) (q : W → ℝ)
    (hp : IsProbability p) (hq : IsProbability q) :
    IsGreatest
      {c : ℝ | ∃ r : V × W → ℝ,
        IsProbability r ∧
        leftMarginal r = p ∧ rightMarginal r = q ∧
        c = capacity (Strong G H) r}
      (capacity (Strong G H) (productLaw p q)) := by
  constructor
  · exact ⟨productLaw p q,
      productLaw_probability p q hp hq,
      productLaw_left p q hq,
      productLaw_right p q hp, rfl⟩
  · rintro c ⟨r,hr,hx,hy,rfl⟩
    apply remove_error
    exact bridge.permutation_estimate p q r hp hq hr hx hy

def JoinEmpty {V W : Type} (G : Rel V) :
    Rel (V ⊕ W) :=
  fun x y =>
    match x, y with
    | .inl u, .inl v => G u v
    | .inr _, .inr _ => False
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True

structure JoinBridge
    {V W : Type}
    [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (G : Rel V) (p : V → ℝ) (q : W → ℝ)
    (γ : ℝ) : Prop where
  lower :
    γ * capacity G p + (1-γ) * entropy q ≤
      capacity (JoinEmpty G) (joinLaw γ p q)
  stabilized_upper :
    ∀ ε : ℝ, 0 < ε →
      capacity (JoinEmpty G) (joinLaw γ p q) +
        (2-γ)*capacity G p + (1+γ)*entropy q ≤
      2*capacity G p + 2*entropy q + ε

theorem join_splitting
    {V W : Type}
    [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    {G : Rel V} {p : V → ℝ} {q : W → ℝ}
    {γ : ℝ} (bridge : JoinBridge G p q γ) :
    capacity (JoinEmpty G) (joinLaw γ p q) =
      γ * capacity G p + (1-γ) * entropy q := by
  exact join_splitting_from_estimates
    _ _ _ _ bridge.lower bridge.stabilized_upper

/-!
  Сертификаты графовых переходов.
-/

structure SchlaefliBridge where
  besselS : BesselCertificate S (fun _ => 3)
  besselB : BesselCertificate B (fun _ => 9)
  besselProduct :
    BesselCertificate (Strong S B) (fun _ => 27)
  independenceB :
    ∀ (n : ℕ) (f : Fin n → X),
      Independent B f → n ≤ 6

theorem alpha_S_exact (C : SchlaefliBridge) :
    (∃ f : Fin 3 → X, Independent S f) ∧
    ∀ (n : ℕ) (f : Fin n → X),
      Independent S f → n ≤ 3 := by
  constructor
  · exact ⟨triple,triple_independent⟩
  · intro n f hf
    have h := constant_bessel
      (by norm_num : (0:ℝ) < 3) C.besselS f hf
    exact_mod_cast h

theorem alpha_B_exact (C : SchlaefliBridge) :
    (∃ f : Fin 6 → X, Independent B f) ∧
    ∀ (n : ℕ) (f : Fin n → X),
      Independent B f → n ≤ 6 :=
  ⟨⟨six,six_independent⟩,C.independenceB⟩

theorem alpha_product_exact (C : SchlaefliBridge) :
    (∃ f : Fin 27 → X × X,
      Independent (Strong S B) f) ∧
    ∀ (n : ℕ) (f : Fin n → X × X),
      Independent (Strong S B) f → n ≤ 27 := by
  constructor
  · exact ⟨diagonal,diagonal_independent⟩
  · intro n f hf
    have h := constant_bessel
      (by norm_num : (0:ℝ) < 27)
      C.besselProduct f hf
    exact_mod_cast h

/-!
  XII. Сборка условных свидетелей OQ1 и OQ2.
-/

structure Witness62 (A T : Type) where
  input : Set A
  twinInput : Set A
  original : T → ℝ
  twin : T → ℝ
  mass : T → ℝ
  sameInput : input = twinInput
  massRange : ∀ x, 0 ≤ mass x ∧ mass x ≤ 1
  originalUpper :
    Envelope original mass (bits 27) (bits 24)
  twinUpper :
    Envelope twin mass (bits 21) (bits 24)
  originalLower : ∃ x, bits 27 ≤ original x
  twinLower : ∃ x, bits 24 ≤ twin x

theorem OQ1_62
    {A T : Type} (W : Witness62 A T) :
    Disjoint (Peaks W.original) (Peaks W.twin) ∧
    ¬ ∃ Ψ : Set A → Set T,
      Ψ W.input = Peaks W.original ∧
      Ψ W.twinInput = Peaks W.twin := by
  have hd := opposite_peaks
    W.original W.twin W.mass
    (bits 27) (bits 24) (bits 21)
    W.massRange W.originalUpper W.twinUpper
    weights_62.2 weights_62.1
    W.originalLower W.twinLower
  have hne : (Peaks W.original).Nonempty := by
    obtain ⟨z,hz⟩ := W.originalLower
    refine ⟨z,?_⟩
    intro y
    have hu := W.originalUpper y
    have hm := (W.massRange y).2
    have hh := mul_nonneg (sub_nonneg.mpr hm)
      (sub_nonneg.mpr weights_62.2.le)
    linear_combination hu + hh + hz
  exact ⟨hd,no_reconstruction _ _ _ _
    W.sameInput hd hne⟩

structure Witness63 (T : Type) where
  score : T → ℝ
  mass : T → ℝ
  line : ℝ → T
  full : T → Prop
  factorOptimal : T → Prop
  upper : Envelope score mass (bits 27) (bits 27)
  zero : bits 27 ≤ score (line 0)
  one : bits 27 ≤ score (line 1)
  concavity :
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      t * score (line 1) + (1-t) * score (line 0) ≤
        score (line t)
  massLine : ∀ t : ℝ, mass (line t) = t
  fullLine : ∀ t : ℝ, 0 < t → t < 1 → full (line t)
  factorZero : ∀ x, factorOptimal x → mass x = 0

theorem OQ1_63
    {T : Type} (W : Witness63 T)
    (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    Peak W.score (W.line t) ∧
    W.score (W.line t) = bits 27 ∧
    W.full (W.line t) ∧
    ¬ W.factorOptimal (W.line t) := by
  have h := equal_weight_line
    W.score W.mass W.line (bits 27)
    W.upper W.zero W.one W.concavity t ht.le ht'.le
  refine ⟨h.1,h.2,W.fullLine t ht ht',?_⟩
  intro hf
  have hm := W.factorZero _ hf
  rw [W.massLine] at hm
  linarith

theorem continuum_injective
    {T : Type} (W : Witness63 T) :
    Function.Injective W.line := by
  intro x y h
  have hh := congrArg W.mass h
  simpa [W.massLine] using hh

structure Witness74 (γ : ℝ) where
  first : ℝ
  second : ℝ
  joint : ℝ
  firstUpper :
    first ≤ γ * bits 3 + (1-γ) * bits 10
  secondUpper :
    second ≤ γ * bits 7 + (1-γ) * bits 10
  jointLower :
    γ * bits 27 + (1-γ) * bits 100 ≤ joint

theorem OQ2_74
    {γ : ℝ} (hγ : 0 < γ) (hγ' : γ < 1)
    (W : Witness74 γ) :
    γ * L ≤ W.joint - W.first - W.second ∧
    γ^2 * L < W.joint - W.first - W.second :=
  defect_R1 γ W.first W.second W.joint hγ hγ'
    W.firstUpper W.secondUpper W.jointLower

/-!
  Для связного свидетеля внешними остаются три
  оценки до сокращения энтропий тегов и хвостового блока.
-/

structure Witness67 (γ : ℝ) where
  first : ℝ
  second : ℝ
  joint : ℝ
  tagEntropy : ℝ
  firstUpper :
    first ≤ γ *
      (tagEntropy + bits 3 + skew γ * bits 3)
      + (1-γ)*bits 13
  secondUpper :
    second ≤ γ * (tagEntropy + bits 7)
      + (1-γ)*bits 13
  jointLower :
    γ * (2*tagEntropy + bits 27 -
      2*skew γ*(1-skew γ)*bits (3/2))
      + 2*(1-γ)*bits 13 ≤ joint

theorem OQ2_67
    {γ : ℝ} (hγ : 0 < γ) (hγ' : γ < 1)
    (W : Witness67 γ) :
    0 < γ^2 * L ∧
    γ^2 * L < W.joint - W.first - W.second := by
  apply defect_R2 γ W.first W.second W.joint hγ hγ'
  have ha := W.firstUpper
  have hb := W.secondUpper
  have hj := W.jointLower
  have hs : γ * (bits 27 - bits 3 - bits 7) = γ * L :=
    congrArg (fun x : ℝ => γ*x) sinergy_identity
  linear_combination ha + hb + hj - hs

end CharpenayZeroError.Core
