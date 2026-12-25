module

public import CharpenayZeroError.Defs
public import CharpenayZeroError.Core

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable section
open scoped Classical BigOperators
open Finset

namespace CharpenayZeroError

variable {V W Y Z I A : Type}
variable {G : Sep V} {H : Sep W} {p : V → ℝ} {q : W → ℝ}

theorem Kraft.lower_product [Fintype I] [Fintype A]
    (h : Kraft G p) {x : A → I → V} (hx : Code G x)
    {c : ℝ} (hc : ∀ a, c ≤ ∏ i, p (x a i)) :
    (Fintype.card A : ℝ) * c ≤ 1 := by
  calc
    _ = ∑ _a : A, c := by simp
    _ ≤ ∑ a, ∏ i, p (x a i) :=
      Finset.sum_le_sum fun a _ => hc a
    _ ≤ 1 := h I A x hx

lemma one_le_prod_real {ι : Type} (s : Finset ι) (f : ι → ℝ)
    (h : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  revert h
  refine Finset.induction_on s (fun _ => by simp) ?_
  intro a s ha ih h
  rw [Finset.prod_insert ha]
  have h1 : 1 ≤ f a := h a (Finset.mem_insert_self a s)
  have h2 : 1 ≤ ∏ i ∈ s, f i :=
    ih fun i hi => h i (Finset.mem_insert_of_mem hi)
  nlinarith

theorem Kraft.upper {m : ℕ} (h : Kraft G p)
    (hw : ∀ v, 1 ≤ (m : ℝ) * p v) : Upper G m := by
  intro I A _ _ x hx
  have he : (Fintype.card A : ℝ) ≤ (m : ℝ) ^ Fintype.card I := by
    calc
      _ = ∑ _a : A, (1 : ℝ) := by simp
      _ ≤ ∑ a, ∏ i, (m : ℝ) * p (x a i) :=
        Finset.sum_le_sum fun a _ =>
          one_le_prod_real Finset.univ _ fun i _ => hw (x a i)
      _ = (m : ℝ) ^ Fintype.card I * ∑ a, ∏ i, p (x a i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      _ ≤ (m : ℝ) ^ Fintype.card I :=
        (mul_le_mul_of_nonneg_left (h I A x hx)
          (by positivity)).trans_eq (mul_one _)
  exact_mod_cast he

/-! Tensor packing. -/

def ten (u : Y → ℝ) (v : Z → ℝ) : Y × Z → ℝ :=
  fun j => u j.1 * v j.2
def pw [Fintype I] (u : I → Y → ℝ) : (I → Y) → ℝ :=
  fun j => ∏ i, u i (j i)

lemma dotC [Fintype Y] (u v : Y → ℝ) : dot u v = dot v u :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma dotTen [Fintype Y] [Fintype Z] (u v : Y → ℝ) (s t : Z → ℝ) :
    dot (ten u s) (ten v t) = dot u v * dot s t := by
  simp only [dot, ten, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma dotPw [Fintype I] [Fintype Y] (u v : I → Y → ℝ) :
    dot (pw u) (pw v) = ∏ i, dot (u i) (v i) := by
  simp only [dot, pw]
  first
    | rw [Fintype.prod_sum]
    | rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Finset.sum_congr rfl fun j _ => Finset.prod_mul_distrib.symm

lemma dotGap [Fintype Y] (s h : Y → ℝ) :
    0 ≤ dot s s - 2 * dot s h + dot h h := by
  have e : ∑ i, (s i - h i) ^ 2 = dot s s - 2 * dot s h + dot h h := by
    unfold dot
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [← e]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

lemma packing [Fintype Y] [Fintype A] (h : Y → ℝ)
    (v : A → Y → ℝ) (w : A → ℝ)
    (hh : dot h h = 1) (vh : ∀ a, dot (v a) h = w a)
    (vv : ∀ a b, dot (v a) (v b) = if a = b then w a else 0) :
    ∑ a, w a ≤ 1 := by
  have hl : ∀ u : Y → ℝ,
      dot (fun i => ∑ a, v a i) u = ∑ a, dot (v a) u := by
    intro u
    simp only [dot, Finset.sum_mul]
    exact Finset.sum_comm
  have hs : dot (fun i => ∑ a, v a i) (fun i => ∑ a, v a i)
      = ∑ a, w a := by
    rw [hl]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [dotC, hl, Finset.sum_eq_single a]
    · simp [vv]
    · intro b _ hb
      simp [vv, hb]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  have g := dotGap (fun i => ∑ a, v a i) h
  rw [hs, hl, hh] at g
  simp only [vh] at g
  linarith

theorem Rep.kraft [Fintype Y] (r : Rep G p Y) : Kraft G p := by
  intro I A _ _ x hx
  refine packing (pw fun _ : I => r.h) (fun a => pw fun i => r.v (x a i))
    (fun a => ∏ i, p (x a i)) ?_ ?_ ?_
  · simp [dotPw, r.hh]
  · intro a
    simp [dotPw, r.vh]
  · intro a b
    simp only [dotPw]
    by_cases e : a = b
    · subst e
      simp [r.vv]
    · rw [if_neg e]
      obtain ⟨i, hi⟩ := hx a b e
      exact Finset.prod_eq_zero (Finset.mem_univ i) (r.orth _ _ hi)

theorem Rep.weight_le_one [Fintype Y] (r : Rep G p Y) (v : V) :
    p v ≤ 1 := by
  have h := dotGap (r.v v) r.h
  rw [r.vv, r.vh, r.hh] at h
  linarith

def Rep.par [Fintype Y] [Fintype Z] (r : Rep G p Y) (s : Rep H q Z) :
    Rep (Par G H) (tensorW p q) (Y × Z) where
  h := ten r.h s.h
  v := fun x => ten (r.v x.1) (s.v x.2)
  hh := by simp [dotTen, r.hh, s.hh]
  vh := fun x => by simp [dotTen, r.vh, s.vh, tensorW]
  vv := fun x => by simp [dotTen, r.vv, s.vv, tensorW]
  orth := by
    intro x y hxy
    rcases (hxy : G x.1 y.1 ∨ H x.2 y.2) with e | e
    · simp [dotTen, r.orth _ _ e]
    · simp [dotTen, s.orth _ _ e]

def Rep.link [Fintype Y] [Fintype Z] (r : Rep G p Y) (s : Rep H q Z) :
    Rep (ConfusableJoin G H) (mix p q) (Y × Z) where
  h := ten r.h s.h
  v := Sum.elim (fun x => ten (r.v x) s.h) (fun y => ten r.h (s.v y))
  hh := by simp [dotTen, r.hh, s.hh]
  vh := by rintro (x | y) <;> simp [mix, dotTen, r.hh, s.hh, r.vh, s.vh]
  vv := by rintro (x | y) <;> simp [mix, dotTen, r.hh, s.hh, r.vv, s.vv]
  orth := by
    rintro (x | x) (y | y) hxy
    · simp [dotTen, r.orth x y hxy]
    · exact (show False from hxy).elim
    · exact (show False from hxy).elim
    · simp [dotTen, s.orth x y hxy]

lemma isq (m : ℕ) :
    (Real.sqrt m)⁻¹ * (Real.sqrt m)⁻¹ = (m : ℝ)⁻¹ := by
  rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg m)]

def emptyRep (m : ℕ) (hm : 0 < m) :
    Rep (CompleteSep m) (flat m) (Fin m) where
  h := fun _ => (Real.sqrt m)⁻¹
  v := fun x i => if i = x then (Real.sqrt m)⁻¹ else 0
  hh := by
    have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    simp only [dot, isq]
    first
      | (rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
         exact mul_inv_cancel₀ hm')
      | simp [hm', hm.ne']
  vh := by
    intro x
    simp only [dot]
    rw [Finset.sum_eq_single x, if_pos rfl]
    · exact isq m
    · intro b _ hb
      simp [hb]
    · intro hx
      exact absurd (Finset.mem_univ x) hx
  vv := by
    intro x
    simp only [dot]
    rw [Finset.sum_eq_single x, if_pos rfl]
    · exact isq m
    · intro b _ hb
      simp [hb]
    · intro hx
      exact absurd (Finset.mem_univ x) hx
  orth := by
    intro x y hxy
    change x ≠ y at hxy
    simp only [dot]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases e : i = x
    · subst e
      simp [hxy]
    · simp [e]

/-! The cubic surface and its integral Gram certificates. -/

lemma zs_fin (n : ℕ) (f : ℕ → ℤ) : zs n f = ∑ i : Fin n, f i := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp [zs]
  | succ n ih => simp only [zs, ih, Finset.sum_range_succ]

instance (i j : X) : Decidable (B i j) :=
  inferInstanceAs (Decidable (D i j = 0))
instance (i j : X) : Decidable (S i j) :=
  inferInstanceAs (Decidable (D i j = -1))

def N (b : Bool) (i j : ℕ) : ℤ :=
  if b then (if i = j then 54 else 0) - 9 * D i j - 5 else 1 + 3 * D i j

theorem lines_check : ∀ i j : X,
    (i = j → D i j = 1) ∧ (i ≠ j → D i j = 0 ∨ D i j = -1) := by
  decide +kernel

theorem D_symm : ∀ i j : X, D i j = D j i := by
  decide +kernel

theorem gramB_check : ∀ i j : X,
    zs 27 (fun k => N true i k * N true j k) = 54 * N true i j := by
  decide +kernel

theorem gramS_check : ∀ i j : X,
    zs 27 (fun k => N false i k * N false j k) = 18 * N false i j := by
  decide +kernel

lemma D_diag (i : X) : D i i = 1 := (lines_check i i).1 rfl
lemma N_true_diag (i : X) : N true i i = 40 := by
  norm_num [N, D_diag]
lemma N_false_diag (i : X) : N false i i = 4 := by
  norm_num [N, D_diag]

lemma N_true_B (i j : X) (h : B i j) : N true i j = -5 := by
  have h0 : D i j = 0 := h
  have hne : i ≠ j := by
    rintro rfl
    rw [D_diag] at h0
    exact one_ne_zero h0
  have hne' : (i : ℕ) ≠ j := fun e => hne (Fin.ext e)
  norm_num [N, h0, hne, hne']

lemma N_false_S (i j : X) (h : S i j) : N false i j = -2 := by
  have h1 : D i j = -1 := h
  norm_num [N, h1]

def gv (M : ℕ → ℕ → ℤ) (w c2 : ℝ) (i : X) (o : Option X) : ℝ :=
  o.elim w fun k => Real.sqrt c2 * M i k

lemma gram_dot (M : ℕ → ℕ → ℤ) (lam : ℤ) (w c2 : ℝ) (hc : 0 ≤ c2)
    (hg : ∀ i j : X, zs 27 (fun k => M i k * M j k) = lam * M i j)
    (i j : X) :
    dot (gv M w c2 i) (gv M w c2 j) = w * w + c2 * lam * M i j := by
  have e : (∑ k : X, (M i k : ℝ) * M j k) = lam * M i j := by
    have := hg i j
    rw [zs_fin] at this
    exact_mod_cast this
  have t : ∀ k : X, Real.sqrt c2 * (M i k : ℝ) * (Real.sqrt c2 * M j k)
      = c2 * ((M i k : ℝ) * M j k) := by
    intro k
    rw [show Real.sqrt c2 * (M i k : ℝ) * (Real.sqrt c2 * M j k)
        = (Real.sqrt c2 * Real.sqrt c2) * ((M i k : ℝ) * M j k) by ring,
      Real.mul_self_sqrt hc]
  simp only [dot, gv, Fintype.sum_option, Option.elim, t]
  rw [← Finset.mul_sum, e]
  ring

def gramRep (F : Sep X) (M : ℕ → ℕ → ℤ) (lam : ℤ) (w c2 : ℝ)
    (hc : 0 ≤ c2)
    (hg : ∀ i j : X, zs 27 (fun k => M i k * M j k) = lam * M i j)
    (hd : ∀ i : X, w * w + c2 * lam * M i i = w)
    (ho : ∀ i j : X, F i j → w * w + c2 * lam * M i j = 0) :
    Rep F (fun _ => w) (Option X) where
  h := fun o => o.elim 1 fun _ => 0
  v := gv M w c2
  hh := by simp [dot, Fintype.sum_option, Option.elim]
  vh := by
    intro i
    simp [dot, Fintype.sum_option, Option.elim, gv]
  vv := fun i => (gram_dot M lam w c2 hc hg i i).trans (hd i)
  orth := fun i j hij => (gram_dot M lam w c2 hc hg i j).trans (ho i j hij)

def repB : Rep B (fun _ => (1 / 9 : ℝ)) (Option X) :=
  gramRep B (N true) 54 (1 / 9) (1 / 21870) (by norm_num) gramB_check
    (fun i => by rw [N_true_diag]; norm_num)
    (fun i j h => by rw [N_true_B i j h]; norm_num)

def repS : Rep S (fun _ => (1 / 3 : ℝ)) (Option X) :=
  gramRep S (N false) 18 (1 / 3) (1 / 324) (by norm_num) gramS_check
    (fun i => by rw [N_false_diag]; norm_num)
    (fun i j h => by rw [N_false_S i j h]; norm_num)

/-! Asymmetric fitting and zero extension. -/

lemma biorthogonal_independent [Fintype Y] [Fintype A]
    (u v : A → Y → ℝ)
    (hd : ∀ a, dot (u a) (v a) = 1)
    (ho : ∀ a b, a ≠ b → dot (u a) (v b) = 0) :
    LinearIndependent ℝ u := by
  rw [Fintype.linearIndependent_iff]
  intro c hc a
  have he : dot (∑ b, c b • u b) (v a) =
      ∑ b, c b * dot (u b) (v a) := by
    unfold dot
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  rw [hc] at he
  have hz : dot (0 : Y → ℝ) (v a) = 0 := by simp [dot]
  rw [hz, Finset.sum_eq_single a] at he
  · simpa [hd] using he.symm
  · intro b _ hba
    rw [ho b a hba, mul_zero]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

theorem Fit.upper [Fintype Y] (f : Fit G Y) :
    Upper G (Fintype.card Y) := by
  intro I A _ _ x hx
  let u : A → (I → Y) → ℝ := fun a => pw fun i => f.l (x a i)
  let v : A → (I → Y) → ℝ := fun a => pw fun i => f.r (x a i)
  have hd : ∀ a, dot (u a) (v a) = 1 := by
    intro a
    simp [u, v, dotPw, f.diag]
  have ho : ∀ a b, a ≠ b → dot (u a) (v b) = 0 := by
    intro a b hab
    obtain ⟨i, hi⟩ := hx a b hab
    simp only [u, v, dotPw]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (f.orth _ _ hi)
  have hdim := (biorthogonal_independent u v hd ho).fintype_card_le_finrank
  first
    | simpa using hdim
    | (rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fun] at hdim
       exact hdim)

def lineL (x : X) (k : Fin 7) : ℝ := leftLine x k
def lineR (x : X) (k : Fin 7) : ℝ := line x k

lemma line_dot (x y : X) : dot (lineL x) (lineR y) = (D x y : ℝ) := by
  first
    | (unfold dot lineL lineR D
       rw [zs_fin]
       push_cast
       done)
    | (simp only [dot, lineL, lineR, D, zs_fin]
       push_cast
       rfl)
    | simp [dot, lineL, lineR, D, zs_fin]

def fitB : Fit B (Fin 7) where
  l := lineL
  r := lineR
  diag := by
    intro x
    simp [line_dot, D_diag]
  orth := by
    intro x y h
    change D x y = 0 at h
    simp [line_dot, h]

def pad {n : ℕ} (u : Fin n → ℝ) (i : Fin (n + 1)) : ℝ :=
  if hi : i.val < n then u ⟨i.val, hi⟩ else 0

lemma dot_pad {n : ℕ} (u v : Fin n → ℝ) :
    dot (pad u) (pad v) = dot u v := by
  unfold dot
  rw [Fin.sum_univ_castSucc]
  have hl (w : Fin n → ℝ) : pad w (Fin.last n) = 0 := by simp [pad]
  have hc (w : Fin n → ℝ) (i : Fin n) : pad w i.castSucc = w i := by
    simp [pad, i.isLt]
  simp only [hl, hc, zero_mul, add_zero]

def unitCoord {n : ℕ} (x i : Fin n) : ℝ := if i = x then 1 else 0

lemma unitCoord_dot {n : ℕ} (x y : Fin n) :
    dot (unitCoord x) (unitCoord y) = if x = y then 1 else 0 := by
  unfold dot unitCoord
  rw [Finset.sum_eq_single x]
  · simp
  · intro i _ hi
    simp [hi]
  · intro hx
    exact (hx (Finset.mem_univ x)).elim

/-! Exact marginal types and strict finite-block obstruction. -/

lemma SameType.occurs [Fintype I] {x : A → I → V}
    (h : SameType x) (a b : A) (i : I) :
    ∃ j, x b j = x a i := by
  have hp :
      0 < (Finset.univ.filter fun j => x a j = x a i).card :=
    Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr
      ⟨Finset.mem_univ i, rfl⟩⟩
  rw [h a b (x a i)] at hp
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hp
  exact ⟨j, (Finset.mem_filter.mp hj).2⟩

lemma marginal_separator [Fintype I]
    {x : A → I → V × W}
    (hx : Code (Par G H) x)
    (hl : SameType (fun a i => (x a i).1))
    (hr : SameType (fun a i => (x a i).2))
    (a b : A) (hab : a ≠ b) :
    ∃ z : V × W, ∀ c : A, ∃ j : I, Par G H z (x c j) := by
  obtain ⟨i, hi⟩ := hx a b hab
  refine ⟨x a i, ?_⟩
  intro c
  rcases (hi : G (x a i).1 (x b i).1 ∨ H (x a i).2 (x b i).2)
      with hg | hh
  · obtain ⟨j, hj⟩ := hl.occurs b c i
    refine ⟨j, Or.inl ?_⟩
    change (x c j).1 = (x b i).1 at hj
    rw [hj]
    exact hg
  · obtain ⟨j, hj⟩ := hr.occurs b c i
    refine ⟨j, Or.inr ?_⟩
    change (x c j).2 = (x b i).2 at hj
    rw [hj]
    exact hh

theorem marginal_extension [Fintype I]
    (sg : ∀ u v, G u v → G v u)
    (sh : ∀ u v, H u v → H v u)
    {x : A → I → V × W}
    (hx : Code (Par G H) x)
    (hl : SameType (fun a i => (x a i).1))
    (hr : SameType (fun a i => (x a i).2))
    (a b : A) (hab : a ≠ b) :
    ∃ y : Option A → I → V × W,
      Code (Par G H) y ∧ ∀ c, y (some c) = x c := by
  obtain ⟨z, hz⟩ := marginal_separator hx hl hr a b hab
  let y : Option A → I → V × W :=
    fun o => o.elim (fun _ => z) x
  refine ⟨y, ?_, fun _ => rfl⟩
  intro u v huv
  cases u with
  | none =>
    cases v with
    | none => exact (huv rfl).elim
    | some c => exact hz c
  | some c =>
    cases v with
    | none =>
      obtain ⟨j, hj⟩ := hz c
      refine ⟨j, ?_⟩
      change G (x c j).1 z.1 ∨ H (x c j).2 z.2
      rcases (hj : G z.1 (x c j).1 ∨ H z.2 (x c j).2) with h | h
      · exact Or.inl (sg _ _ h)
      · exact Or.inr (sh _ _ h)
    | some d =>
      exact hx c d (fun e => huv (congrArg some e))

theorem strict_marginal_upper [Fintype I] [Fintype A]
    {m : ℕ} (hu : Upper (Par G H) m)
    (sg : ∀ u v, G u v → G v u)
    (sh : ∀ u v, H u v → H v u)
    {x : A → I → V × W}
    (hx : Code (Par G H) x)
    (hl : SameType (fun a i => (x a i).1))
    (hr : SameType (fun a i => (x a i).2))
    (a b : A) (hab : a ≠ b) :
    Fintype.card A < m ^ Fintype.card I := by
  obtain ⟨y, hy, _⟩ := marginal_extension sg sh hx hl hr a b hab
  have h := hu I (Option A) y hy
  rw [Fintype.card_option] at h
  exact Nat.lt_of_succ_le h

/-! Named graphs, the shifted fit `fitG1`, concrete exact capacities. -/

lemma S_symm : ∀ u v : X, S u v → S v u := by
  intro u v h
  change D v u = -1
  rw [D_symm v u]
  exact h

def l1 (x : X) : Option (Fin 7) → ℝ
  | none => 1 / 2
  | some k => lineL x k / 2

def r1 (y : X) : Option (Fin 7) → ℝ
  | none => 1
  | some k => lineR y k

lemma g1_dot (x y : X) : dot (l1 x) (r1 y) = (1 + (D x y : ℝ)) / 2 := by
  have h := line_dot x y
  unfold dot at h ⊢
  simp only [Fintype.sum_option, l1, r1]
  have hs : ∑ k : Fin 7, lineL x k / 2 * lineR y k
      = (∑ k : Fin 7, lineL x k * lineR y k) / 2 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hs, h]
  ring

def fitG1 : Fit G1 (Option (Fin 7)) where
  l := l1
  r := r1
  diag := by
    intro x
    rw [g1_dot, D_diag]
    norm_num
  orth := by
    intro x y h
    change D x y = -1 at h
    rw [g1_dot, h]
    norm_num

theorem upper_G1_fit : Upper G1 8 := by
  have h := fitG1.upper
  rwa [Fintype.card_option, Fintype.card_fin] at h

theorem upper_G0_fit : Upper G0 7 := by
  have h := fitB.upper
  rwa [Fintype.card_fin] at h

theorem hitComplete (m : ℕ) : Hit (CompleteSep m) m := ⟨id, fun _ _ h => h⟩

theorem Hit.par {m k : ℕ} (hg : Hit G m) (hh : Hit H k) :
    Hit (Par G H) (m * k) := by
  obtain ⟨x, hx⟩ := hg
  obtain ⟨y, hy⟩ := hh
  refine ⟨fun a => (x (finProdFinEquiv.symm a).1,
    y (finProdFinEquiv.symm a).2), ?_⟩
  intro a b hab
  have hne : finProdFinEquiv.symm a ≠ finProdFinEquiv.symm b :=
    fun e => hab (finProdFinEquiv.symm.injective e)
  by_cases h1 : (finProdFinEquiv.symm a).1 = (finProdFinEquiv.symm b).1
  · exact Or.inr (hy _ _ fun h2 => hne (Prod.ext h1 h2))
  · exact Or.inl (hx _ _ h1)

theorem hitS : Hit S 3 :=
  ⟨![0, 6, 22], by
    first
      | decide +kernel
      | (intro a b h
         fin_cases a <;> fin_cases b <;>
           first | exact absurd rfl h | decide +kernel)⟩

theorem upperS : Upper S 3 :=
  repS.kraft.upper (m := 3) fun _ => by norm_num

theorem exact_S : Exact S 3 := ⟨hitS, upperS⟩

theorem exact_complete (m : ℕ) (hm : 0 < m) : Exact (CompleteSep m) m := by
  refine ⟨hitComplete m, (emptyRep m hm).kraft.upper (m := m) fun _ => ?_⟩
  have h : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  exact (mul_inv_cancel₀ h).ge

theorem upperParS8 : Upper (Par S (CompleteSep 8)) (3 * 8) :=
  (repS.par (emptyRep 8 (by norm_num))).kraft.upper (m := 3 * 8) fun _ => by
    simp only [tensorW, flat]
    norm_num

theorem exact_parS8 : Exact (Par S (CompleteSep 8)) (3 * 8) :=
  ⟨Hit.par hitS (hitComplete 8), upperParS8⟩

theorem eight_mul_three_lt : 8 * 3 < 27 := by norm_num

theorem parS8_capacity_lt_alphabet : 3 * 8 < Fintype.card X := by simp

/-! Empirical types, L∞-typicality, typical codes. -/

lemma sameType_of_typical0 [Fintype I] {x : A → I → V} {p : V → ℝ}
    (h : ∀ a, LinfTypical p 0 (x a)) : SameType x := by
  intro a b v
  have e : (occ (x a) v : ℝ) / Fintype.card I
      = (occ (x b) v : ℝ) / Fintype.card I := by
    have h1 := sub_eq_zero.mp (abs_nonpos_iff.mp (h a v))
    have h2 := sub_eq_zero.mp (abs_nonpos_iff.mp (h b v))
    unfold empFreq at h1 h2
    rw [h1, h2]
  show occ (x a) v = occ (x b) v
  by_cases hn : Fintype.card I = 0
  · have h1 : occ (x a) v ≤ Fintype.card I := Finset.card_le_univ _
    have h2 : occ (x b) v ≤ Fintype.card I := Finset.card_le_univ _
    omega
  · have hn' : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have h3 := (div_left_inj' hn').mp e
    exact_mod_cast h3

lemma sum_fiber [Fintype I] [Fintype V] (x : I → V) (g : V → ℝ) :
    ∑ i, g (x i) = ∑ v, (occ x v : ℝ) * g v := by
  have h1 : ∀ i, g (x i) = ∑ v, if x i = v then g v else 0 := by
    intro i
    simp [Finset.sum_ite_eq]
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul]
  first | rfl | simp [occ]

/-- Operational typical-code bound (Kraft form, arbitrary `δ`). -/
theorem Kraft.typical_bound [Fintype V] [Fintype I] [Fintype A]
    {w : V → ℝ} (hK : Kraft G w) (hw0 : ∀ v, 0 < w v) (hw1 : ∀ v, w v ≤ 1)
    {p : V → ℝ} {δ : ℝ} {x : A → I → V} (hx : Code G x)
    (ht : ∀ a, LinfTypical p δ (x a)) :
    (Fintype.card A : ℝ) ≤
      Real.exp (Fintype.card I * ∑ v, (p v + δ) * -Real.log (w v)) := by
  obtain ⟨E, hE⟩ : ∃ E : ℝ,
      E = Fintype.card I * ∑ v, (p v + δ) * -Real.log (w v) := ⟨_, rfl⟩
  rw [← hE]
  have hc : ∀ a, Real.exp (-E) ≤ ∏ i, w (x a i) := by
    intro a
    have hp : ∏ i, w (x a i) = Real.exp (∑ i, Real.log (w (x a i))) := by
      rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun i _ => (Real.exp_log (hw0 _)).symm
    rw [hp, Real.exp_le_exp, sum_fiber (x a) (fun v => Real.log (w v))]
    have hE' : -E = ∑ v, (Fintype.card I : ℝ) * (p v + δ) * Real.log (w v) := by
      rw [hE, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [hE']
    refine Finset.sum_le_sum fun v _ => ?_
    have hl : Real.log (w v) ≤ 0 := Real.log_nonpos (hw0 v).le (hw1 v)
    have hcnt : (occ (x a) v : ℝ) ≤ Fintype.card I * (p v + δ) := by
      have h1 := (abs_le.mp (ht a v)).2
      unfold empFreq at h1
      by_cases hn : Fintype.card I = 0
      · have h0' : occ (x a) v ≤ Fintype.card I := Finset.card_le_univ _
        have h0 : occ (x a) v = 0 := by omega
        rw [h0, hn]
        simp
      · have hpos : (0 : ℝ) < Fintype.card I :=
          Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        have h2 : (occ (x a) v : ℝ) / Fintype.card I ≤ p v + δ := by linarith
        first
          | (rw [div_le_iff₀ hpos] at h2; linarith)
          | (rw [div_le_iff hpos] at h2; linarith)
    have := mul_le_mul_of_nonpos_right hcnt hl
    linarith
  have h := hK.lower_product hx hc
  have hpos := Real.exp_pos E
  have e : Real.exp (-E) * Real.exp E = 1 := by
    rw [← Real.exp_add]
    simp
  have h2 := mul_le_mul_of_nonneg_right h hpos.le
  calc (Fintype.card A : ℝ)
      = Fintype.card A * (Real.exp (-E) * Real.exp E) := by rw [e, mul_one]
    _ = Fintype.card A * Real.exp (-E) * Real.exp E := by ring
    _ ≤ 1 * Real.exp E := h2
    _ = Real.exp E := one_mul _

theorem typical_bound_S [Fintype I] [Fintype A] {p : X → ℝ} {δ : ℝ}
    {x : A → I → X} (hx : Code S x) (ht : ∀ a, LinfTypical p δ (x a)) :
    (Fintype.card A : ℝ) ≤
      Real.exp (Fintype.card I *
        ∑ v, (p v + δ) * -Real.log ((fun _ => (1 / 3 : ℝ)) v)) :=
  repS.kraft.typical_bound (fun _ => by norm_num) (fun _ => by norm_num) hx ht

/-- Operational strict bound for exactly typical codes. -/
theorem typical_code_strict [Fintype I] [Fintype A] {m : ℕ}
    (hu : Upper (Par G H) m)
    (sg : ∀ u v, G u v → G v u) (sh : ∀ u v, H u v → H v u)
    {x : A → I → V × W} (hx : TypicalCode G H p q 0 x)
    (a b : A) (hab : a ≠ b) :
    Fintype.card A < m ^ Fintype.card I :=
  strict_marginal_upper hu sg sh hx.1
    (sameType_of_typical0 (x := fun a i => (x a i).1) fun c => (hx.2 c).1)
    (sameType_of_typical0 (x := fun a i => (x a i).2) fun c => (hx.2 c).2)
    a b hab

theorem typical_code_parS8 [Fintype I] [Fintype A]
    {p : X → ℝ} {q : Fin 8 → ℝ} {x : A → I → X × Fin 8}
    (hx : TypicalCode S (CompleteSep 8) p q 0 x) (a b : A) (hab : a ≠ b) :
    Fintype.card A < (3 * 8) ^ Fintype.card I :=
  typical_code_strict upperParS8 S_symm (fun _ _ h => Ne.symm h) hx a b hab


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
      Nonempty (Fit G Y) → Upper G (Fintype.card Y)) :=
  ⟨fun ⟨r⟩ => r.kraft,
   fun ⟨r⟩ ⟨s⟩ => ⟨⟨r.par s⟩, ⟨r.link s⟩⟩,
   fun h hw => h.upper hw,
   fun ⟨f⟩ => f.upper⟩

theorem schlafli_27_lines_haemers_and_exact_parallel_capacity :
    (∀ i j : X, (i = j → D i j = 1) ∧ (i ≠ j → D i j = 0 ∨ D i j = -1) ∧ D i j = D j i) ∧
    Upper G0 7 ∧
    Upper G1 8 ∧
    Kraft B (fun _ => (1 / 9 : ℝ)) ∧
    Kraft S (fun _ => (1 / 3 : ℝ)) ∧
    Exact S 3 ∧
    Exact (CompleteSep 8) 8 ∧
    Exact (Par S (CompleteSep 8)) (3 * 8) ∧
    3 * 8 < Fintype.card X :=
  ⟨fun i j => ⟨(lines_check i j).1, (lines_check i j).2, D_symm i j⟩,
   upper_G0_fit, upper_G1_fit, repB.kraft, repS.kraft,
   exact_S, exact_complete 8 (by norm_num), exact_parS8, parS8_capacity_lt_alphabet⟩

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
      ∀ a b : A, a ≠ b → Fintype.card A < (3 * 8) ^ Fintype.card I) :=
  ⟨fun hK hw0 hw1 hx ht => hK.typical_bound hw0 hw1 hx ht,
   fun hx ht => typical_bound_S hx ht,
   fun hu sg sh hx a b hab => typical_code_strict hu sg sh hx a b hab,
   fun hx a b hab => typical_code_parS8 hx a b hab⟩

end CharpenayZeroError

end
