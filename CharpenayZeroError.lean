module

public import CharpenayZeroError.Defs
public import CharpenayZeroError.Core
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

namespace CharpenayZeroError

structure Fit {V : Type} (g : Sep V) (D : Type) [Fintype D] where
  L : V → D → ℚ
  R : V → D → ℚ
  diag : ∀ v, ∑ j, L v j * R v j = 1
  orth : ∀ u v, g u v → ∑ j, L u j * R v j = 0

theorem Fit.upper {V D : Type} [Fintype D] {g : Sep V} (f : Fit g D) :
    Upper g (Fintype.card D) := by
  intro I A _ _ x hx
  classical
  let L (a : A) (z : I → D) := ∏ i, f.L (x a i) (z i)
  let R (a : A) (z : I → D) := ∏ i, f.R (x a i) (z i)
  have pair (a b : A) : ∑ z, L a z * R b z = if a = b then 1 else 0 := by
    have e : ∑ z, L a z * R b z =
        ∏ i, ∑ j, f.L (x a i) j * f.R (x b i) j := by
      rw [Fintype.prod_sum]
      simp only [L, R, Finset.prod_mul_distrib]
    rw [e]
    split
    · subst b
      exact Finset.prod_eq_one fun i _ => f.diag _
    · rename_i h
      obtain ⟨i, hi⟩ := hx a b h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (f.orth _ _ hi)
  have li : LinearIndependent ℚ L := by
    rw [Fintype.linearIndependent_iff]
    intro c hc b
    have hz (z : I → D) : ∑ a, c a * L a z = 0 := by
      simpa [Finset.sum_apply] using congrFun hc z
    calc
      c b = ∑ a, c a * (∑ z, L a z * R b z) := by simp [pair]
      _ = ∑ z, (∑ a, c a * L a z) * R b z := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
      _ = 0 := by simp [hz]
  simpa [Module.finrank_pi, Fintype.card_fun] using li.fintype_card_le_finrank

structure Rep {V : Type} (g : Sep V) (w : V → ℚ) (Y : Type) [Fintype Y] where
  d : Y → ℚ
  h : Y → ℚ
  vec : V → Y → ℚ
  dn : ∀ y, 0 ≤ d y
  hn : ∑ y, d y * h y * h y = 1
  handle : ∀ v, ∑ y, d y * h y * vec v y = w v
  diag : ∀ v, ∑ y, d y * vec v y * vec v y = w v
  orth : ∀ u v, g u v → ∑ y, d y * vec u y * vec v y = 0

theorem Rep.kraft {V Y : Type} [Fintype Y] {g : Sep V} {w : V → ℚ}
    (r : Rep g w Y) : Kraft g w := by
  intro I A _ _ x hx
  classical
  let D (z : I → Y) := ∏ i, r.d (z i)
  let tensor (f : I → Y → ℚ) (z : I → Y) := ∏ i, f i (z i)
  let H := tensor (fun _ => r.h)
  let U (a : A) := tensor (fun i => r.vec (x a i))
  let ip (f h : (I → Y) → ℚ) := ∑ z, D z * f z * h z
  let T (z : I → Y) := ∑ a, U a z
  have fac (f h : I → Y → ℚ) :
      ip (tensor f) (tensor h) = ∏ i, ∑ y, r.d y * f i y * h i y := by
    rw [Fintype.prod_sum]
    simp only [ip, tensor, D, Finset.prod_mul_distrib]
  have lin (f : (I → Y) → ℚ) : ip f T = ∑ a, ip f (U a) := by
    simp only [ip, T, Finset.mul_sum]
    rw [Finset.sum_comm]
  have sym (f h : (I → Y) → ℚ) : ip f h = ip h f := by
    unfold ip
    refine Finset.sum_congr rfl ?_
    intro z _
    ring
  have hh : ip H H = 1 := by
    unfold H; rw [fac]; exact Finset.prod_eq_one fun _ _ => r.hn
  have ht : ip H T = ∑ a, ∏ i, w (x a i) := by
    rw [lin]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold H U; rw [fac]; exact Finset.prod_congr rfl fun _ _ => r.handle _
  have tt : ip T T = ∑ a, ∏ i, w (x a i) := by
    rw [lin]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sym T, lin, Finset.sum_eq_single a]
    · unfold U; rw [fac]; exact Finset.prod_congr rfl fun _ _ => r.diag _
    · intro b _ h
      unfold U; rw [fac]
      obtain ⟨i, hi⟩ := hx a b (Ne.symm h)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (r.orth _ _ hi)
    · simp
  have e : 0 ≤ ip H H - 2 * ip H T + ip T T := by
    unfold ip
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun z _ => ?_
    have hd : 0 ≤ D z := Finset.prod_nonneg fun _ _ => r.dn _
    calc
      0 ≤ D z * (H z - T z) ^ 2 :=
        mul_nonneg hd (sq_nonneg _)
      _ = _ := by ring
  rw [hh, ht, tt] at e
  linarith only [e]

private lemma qprod_le_qprod {ι : Type*} {s : Finset ι} {f g : ι → ℚ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have h0a : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have ha_le : f a ≤ g a := h a (Finset.mem_insert_self a s)
    have h0s : ∀ i ∈ s, 0 ≤ f i :=
      fun i hi => h0 i (Finset.mem_insert.mpr (Or.inr hi))
    have hs_le : ∀ i ∈ s, f i ≤ g i :=
      fun i hi => h i (Finset.mem_insert.mpr (Or.inr hi))
    have hps : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg h0s
    exact mul_le_mul ha_le (ih h0s hs_le) hps (le_trans h0a ha_le)

lemma Kraft.upper {V : Type} {g : Sep V} {w : V → ℚ} {m : ℕ}
    (K : Kraft g w) (hm : 0 < m) (hw : ∀ v, (m : ℚ)⁻¹ ≤ w v) : Upper g m := by
  intro I A _ _ x hx
  have e : (Fintype.card A : ℚ) * ((m : ℚ)⁻¹) ^ Fintype.card I ≤ 1 := by
    calc
      _ = ∑ _a : A, ∏ _i : I, (m : ℚ)⁻¹ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Finset.prod_const, Finset.card_univ]
      _ ≤ ∑ a, ∏ i, w (x a i) := by
        refine Finset.sum_le_sum ?_
        intro a _
        refine qprod_le_qprod ?_ ?_
        · intro i _
          positivity
        · intro i _
          exact hw (x a i)
      _ ≤ 1 := K I A x hx
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul] at e
  exact_mod_cast e

lemma colored {V W C : Type} [Fintype C] {g : Sep V} {h : Sep W} {w : V → ℚ}
    (K : Kraft g w) (c : W → C) (hc : ∀ a b, h a b → c a ≠ c b)
    (t : C → ℚ) (ht : ∀ j, 0 ≤ t j) (hs : ∑ j, t j = 1) :
    Kraft (Par g h) (fun v => w v.1 * t (c v.2)) := by
  intro I A _ _ x hx
  classical
  let f (a : A) (i : I) := c (x a i).2
  let F (a : A) := ∏ i, w (x a i).1
  let T (z : I → C) := ∏ i, t (z i)
  have hf (z : I → C) : ∑ a : {a // f a = z}, F a.1 ≤ 1 := by
    apply K I {a // f a = z} (fun a i => (x a.1 i).1)
    intro a b hab
    obtain ⟨i, hi⟩ := hx a.1 b.1 (fun e => hab (Subtype.ext e))
    exact ⟨i, hi.resolve_right fun e => hc _ _ e (congrFun (a.2.trans b.2.symm) i)⟩
  calc
    _ = ∑ b : (Σ z : I → C, {a : A // f a = z}),
        F b.2.1 * T b.1 := by
      refine Fintype.sum_equiv (Equiv.sigmaFiberEquiv f).symm _ _ ?_
      intro a
      change (∏ i, w (x a i).1 * t (f a i)) =
        (∏ i, w (x a i).1) * (∏ i, t (f a i))
      rw [Finset.prod_mul_distrib]
    _ = ∑ z, ∑ a : {a // f a = z}, F a.1 * T z := by
      rw [Fintype.sum_sigma]
    _ ≤ ∑ z, T z := by
      refine Finset.sum_le_sum fun z _ => ?_
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => ht _) (hf z)
    _ = 1 := by
      have e : (∏ _i : I, ∑ j : C, t j) = ∑ z : I → C, T z := by
        unfold T
        rw [Fintype.prod_sum]
      rw [← e]
      exact Finset.prod_eq_one fun _ _ => hs

lemma diagL : ∀ v : X, L_int v v = -1 := by decide +kernel
lemma complement : ∀ u v : X, u ≠ v → S u v ∨ B u v := by decide +kernel

def fitB : Fit B (Fin 7) where
  L v k := if k = 0 then -(D v 0 : ℚ) else (D v k : ℚ)
  R v k := D v k
  diag v := by
    have e := congrArg (fun z : ℤ => (z : ℚ)) (diagL v)
    norm_num [L_int] at e
    simp [Fin.sum_univ_succ]
    linarith
  orth u v h := by
    have e := congrArg (fun z : ℤ => (z : ℚ)) h.2
    norm_num [L_int] at e
    simp [Fin.sum_univ_succ]
    linarith

def weight : J → ℚ := Sum.elim (fun _ => 1 / 3) (fun _ => 1 / 2)

def raw : J → ℕ → ℤ
  | .inl v, k => if k = 0 then 1 else if k = 8 then 0 else if k = 7 then 1 - D v 0
      else 6 * D v ⟨k % 7, Nat.mod_lt _ (by decide)⟩ + 3 * D v 0 - 1
  | .inr j, k => if k = 0 then 1 else if k = 8 then (if j = 0 then 1 else -1) else 0

def Z (u v : J) : ℤ :=
  24 * raw u 0 * raw v 0 + raw u 1 * raw v 1 + raw u 2 * raw v 2 +
  raw u 3 * raw v 3 + raw u 4 * raw v 4 + raw u 5 * raw v 5 +
  raw u 6 * raw v 6 + 18 * raw u 7 * raw v 7 + 24 * raw u 8 * raw v 8

private lemma zS : ∀ u v : X, Z (.inl u) (.inl v) = 36 - 36 * L_int u v := by
  decide +kernel

private lemma zR : ∀ i j : Fin 2,
    Z (.inr i) (.inr j) = if i = j then 48 else 0 := by
  decide +kernel

def d (i : Fin 9) : ℚ :=
  if i.val = 0 ∨ i.val = 8 then 1 else if i.val = 7 then 3 / 4 else 1 / 24

def vec (v : J) (i : Fin 9) : ℚ := weight v * raw v i.val

private lemma gram (u v : J) :
    ∑ i, d i * vec u i * vec v i = weight u * weight v * (Z u v : ℚ) / 24 := by
  norm_num [Fin.sum_univ_succ, d, vec, Z, Fin.val_succ]
  ring

def repG : Rep G weight (Fin 9) where
  d := d
  h i := if i = 0 then 1 else 0
  vec := vec
  dn i := by unfold d; split_ifs <;> norm_num
  hn := by norm_num [Fin.sum_univ_succ, d]
  handle v := by
    rw [Finset.sum_eq_single (0 : Fin 9)]
    · cases v <;> norm_num [d, vec, raw, weight]
    · intro i _ hi
      simp [hi]
    · simp
  diag v := by
    rw [gram]
    cases v with
    | inl u => rw [zS, diagL]; norm_num [weight]
    | inr j => rw [zR, if_pos rfl]; norm_num [weight]
  orth u v h := by
    rw [gram]
    cases u with
    | inl a =>
      cases v with
      | inl b =>
        change L_int a b = 1 at h
        rw [zS, h]
        norm_num
      | inr b => exact False.elim h
    | inr a =>
      cases v with
      | inl b => exact False.elim h
      | inr b =>
        change a ≠ b at h
        rw [zR, if_neg h]
        norm_num

def color (v : X) : Fin 9 :=
  match v.val with
  | 0 | 7 | 12 => 0 | 1 | 8 | 17 => 1 | 2 | 9 | 21 => 2
  | 3 | 10 | 24 => 3 | 4 | 11 | 26 => 4 | 5 | 6 | 16 => 5
  | 14 | 20 | 22 => 6 | 13 | 19 | 25 => 7 | _ => 8

lemma proper : ∀ u v, B u v → color u ≠ color v := by decide +kernel
def tri : Fin 3 → X := fun i => if i = 0 then 0 else if i = 1 then 7 else 12
lemma triangle : ∀ i j, i ≠ j → S (tri i) (tri j) := by decide +kernel

lemma ks : Kraft S (fun _ => 1 / 3) :=
  fun I A _ _ x hx => repG.kraft I A (fun a i => .inl (x a i)) hx

lemma sum_const_fin9 : ∑ _j : Fin 9, (1 / 9 : ℚ) = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

lemma productUpper {V : Type} {g : Sep V} {w : V → ℚ} (K : Kraft g w)
    (hw : ∀ v, (1 / 3 : ℚ) ≤ w v) : Upper (Par g B) 27 := by
  have K' := colored K color proper (fun _ => 1 / 9) (by intro; norm_num) sum_const_fin9
  refine K'.upper (m := 27) (by decide) ?_
  intro v
  change ((27 : ℕ) : ℚ)⁻¹ ≤ w v.1 * (1 / 9 : ℚ)
  calc
    _ = (1 / 3 : ℚ) * (1 / 9 : ℚ) := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right (hw v.1) (by norm_num)

lemma hitS : Hit S 3 :=
  ⟨Fin 3, inferInstance, fun a _ => tri a,
    fun a b h => ⟨0, triangle a b h⟩, by simp⟩

lemma hitB : Hit B 6 := by
  let e : Fin 6 → X := fun i => ⟨i.val, by omega⟩
  have h : ∀ i j, i ≠ j → B (e i) (e j) := by unfold e; decide +kernel
  exact ⟨Fin 6, inferInstance, fun a _ => e a, fun a b n => ⟨0, h a b n⟩, by simp⟩

def col (v : X) : Fin 3 := if v = 0 then 0 else if v.val < 12 then 1 else 2
lemma col_ok : ∀ u v, W11 u → W11 v → S u v → col u ≠ col v := by decide +kernel

theorem haemers_W11_Par_S_B_21 {I A : Type} [Fintype I] [Fintype A]
    {x : A → I → X × X} (hx : Code (Par S B) x) (hw : ∀ a i, W11 (x a i).1) :
    Fintype.card A ≤ 21 ^ Fintype.card I := by
  classical
  let f (a : A) (i : I) := col (x a i).1
  have h (z : I → Fin 3) : Fintype.card {a // f a = z} ≤ 7 ^ Fintype.card I := by
    have hu : Upper B 7 := by simpa using fitB.upper
    apply hu I _ (fun a i => (x a.1 i).2)
    intro a b hab
    obtain ⟨i, hi⟩ := hx a.1 b.1 (fun e => hab (Subtype.ext e))
    exact ⟨i, hi.resolve_left fun e =>
      col_ok _ _ (hw _ _) (hw _ _) e (congrFun (a.2.trans b.2.symm) i)⟩
  rw [Fintype.card_congr (Equiv.sigmaFiberEquiv f).symm, Fintype.card_sigma]
  calc
    _ ≤ ∑ _z : I → Fin 3, 7 ^ Fintype.card I := Finset.sum_le_sum fun z _ => h z
    _ = _ := by simp [← mul_pow]

lemma tri_mem_W11 : ∀ i : Fin 3, W11 (tri i) := by decide +kernel

lemma exact_SW11_3 : Exact SW11 3 := by
  refine ⟨?_, ?_⟩
  · refine ⟨Fin 3, inferInstance, fun a _ => ⟨tri a, tri_mem_W11 a⟩, ?_, by simp⟩
    intro a b h
    exact ⟨0, triangle a b h⟩
  · intro I A _ _ x hx
    exact (ks.upper (m := 3) (by decide) (by intro; norm_num)) I A (fun a i => (x a i).1) hx

lemma upper_Par_SW11_B_21 : Upper (Par SW11 B) 21 := by
  intro I A _ _ x hx
  exact haemers_W11_Par_S_B_21 (x := fun a i => ((x a i).1.1, (x a i).2)) hx
    (fun a i => (x a i).1.2)

theorem genuinely_confusable_product_capacities_and_synergy :
    GenuinelyConfusable S ∧ GenuinelyConfusable B ∧
    Exact S 3 ∧ Hit B 6 ∧ Upper B 7 ∧ Exact (Par S B) 27 ∧
    GenuinelyConfusable G ∧ GenuinelyConfusable SW11 ∧
    GenuinelyConfusable (Par S B) ∧ GenuinelyConfusable (Par G B) ∧
    Exact G 3 ∧ Exact SW11 3 ∧ Exact (Par G B) 27 ∧ Upper (Par SW11 B) 21 ∧
    3 * 7 < 27 := by
  have hw : ∀ v, (1 / 3 : ℚ) ≤ weight v := by intro v; cases v <;> norm_num [weight]
  have hw7 : W11 7 := by decide +kernel
  have hw8 : W11 8 := by decide +kernel
  refine ⟨⟨0, 1, by decide, by decide⟩, ⟨0, 7, by decide, by decide⟩,
    ⟨hitS, ks.upper (m := 3) (by decide) (by intro; norm_num)⟩, hitB,
    by simpa using fitB.upper, ⟨?_, productUpper ks (fun _ => le_rfl)⟩,
    ⟨.inl 0, .inr 0, by decide, by simp [G, ConfusableJoin]⟩,
    ⟨⟨7, hw7⟩, ⟨8, hw8⟩, (fun h => (by decide : (7 : X) ≠ 8) (congrArg Subtype.val h)),
      by change ¬ S 7 8; decide⟩,
    ⟨(0, 0), (0, 7), by decide, by simp [Par]; decide⟩,
    ⟨(.inl 0, 0), (.inr 0, 0), by decide, by simp [Par, G, ConfusableJoin, B]⟩,
    ⟨?_, repG.kraft.upper (m := 3) (by decide)
      (by intro v; simpa [one_div] using hw v)⟩,
    exact_SW11_3,
    ⟨?_, productUpper repG.kraft hw⟩,
    upper_Par_SW11_B_21,
    by decide⟩
  · exact ⟨X, inferInstance, fun a _ => (a, a), fun a b h => ⟨0, complement a b h⟩, by simp⟩
  · exact ⟨Fin 3, inferInstance, fun a _ => .inl (tri a),
      fun a b h => ⟨0, triangle a b h⟩, by simp⟩
  · exact ⟨X, inferInstance, fun a _ => (.inl a, a),
      fun a b h => ⟨0, complement a b h⟩, by simp⟩

/-! ### Elementary rational power & Bernoulli helpers -/

private lemma bernoulli_ge {a : ℚ} (ha : -1 ≤ a) :
    ∀ n : ℕ, 1 + (n : ℚ) * a ≤ (1 + a) ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := bernoulli_ge ha n
    have h1 : 0 ≤ 1 + a := by linarith
    have h2 : (1 + (n : ℚ) * a) * (1 + a) ≤ (1 + a) ^ n * (1 + a) :=
      mul_le_mul_of_nonneg_right ih h1
    have h3 : 0 ≤ (n : ℚ) * a ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg a)
    have hexp : (1 + (n : ℚ) * a) * (1 + a) = 1 + ((n : ℚ) + 1) * a + (n : ℚ) * a ^ 2 := by ring
    rw [pow_succ]
    push_cast
    linarith

private lemma qpow_mono {a b : ℚ} (ha : 0 ≤ a) (h : a ≤ b) : ∀ n : ℕ, a ^ n ≤ b ^ n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, pow_succ]
    exact mul_le_mul (qpow_mono ha h n) h ha (pow_nonneg (le_trans ha h) n)

private lemma qpow_right_mono {a : ℚ} (ha : 1 ≤ a) {m n : ℕ} (h : m ≤ n) : a ^ m ≤ a ^ n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  have hd : (1 : ℚ) ≤ a ^ d := by
    simpa using qpow_mono (by norm_num : (0 : ℚ) ≤ 1) ha d
  exact le_mul_of_one_le_right (pow_nonneg (by linarith) m) hd

private lemma bernoulli_three_halves (n k : ℕ) (hn : 0 < n) :
    (1 + (k : ℚ) / (3 * (n : ℚ))) ^ n ≤ (3 / 2 : ℚ) ^ k := by
  have hnpos : (0 : ℚ) < n := Nat.cast_pos.mpr hn
  have hden : (0 : ℚ) < 3 * (n : ℚ) + 1 := by linarith
  have hbase : (1 + 1 / (3 * (n : ℚ))) ^ n ≤ 3 / 2 := by
    have ha : (-1 : ℚ) ≤ -(1 / (3 * (n : ℚ) + 1)) := by
      have : (1 : ℚ) / (3 * (n : ℚ) + 1) ≤ 1 := by
        rw [div_le_one hden]; linarith
      linarith
    have hb := bernoulli_ge ha n
    have hmul_inv : (1 + -(1 / (3 * (n : ℚ) + 1))) *
        (1 + 1 / (3 * (n : ℚ))) = 1 := by
      field_simp <;> ring
    have hlow : (2 / 3 : ℚ) ≤ 1 + (n : ℚ) * -(1 / (3 * (n : ℚ) + 1)) := by
      have he : 1 + (n : ℚ) * -(1 / (3 * (n : ℚ) + 1)) =
          (2 * (n : ℚ) + 1) / (3 * (n : ℚ) + 1) := by
        field_simp <;> ring
      rw [he, le_div_iff₀ hden]
      linarith
    have hmul := mul_le_mul_of_nonneg_right (hlow.trans hb)
      (show (0 : ℚ) ≤ (1 + 1 / (3 * (n : ℚ))) ^ n by positivity)
    rw [← mul_pow, hmul_inv, one_pow] at hmul
    linarith only [hmul]
  have h1 : 1 + (k : ℚ) / (3 * (n : ℚ)) ≤ (1 + 1 / (3 * (n : ℚ))) ^ k := by
    have ha : (-1 : ℚ) ≤ 1 / (3 * (n : ℚ)) :=
      le_trans (by norm_num : (-1 : ℚ) ≤ 0) (by positivity)
    have hk := bernoulli_ge ha k
    have heq : (k : ℚ) * (1 / (3 * (n : ℚ))) = (k : ℚ) / (3 * (n : ℚ)) := by ring
    rwa [heq] at hk
  calc
    (1 + (k : ℚ) / (3 * (n : ℚ))) ^ n ≤ ((1 + 1 / (3 * (n : ℚ))) ^ k) ^ n :=
      qpow_mono (by positivity) h1 n
    _ = ((1 + 1 / (3 * (n : ℚ))) ^ n) ^ k := by rw [← pow_mul, mul_comm k n, pow_mul]
    _ ≤ (3 / 2 : ℚ) ^ k := qpow_mono (by positivity) hbase k

/-! ### Positive-tolerance mixed-marginal rate loss & endpoint sharpness on `G` -/

lemma rate_mixed {I A : Type} [Fintype I] [Fintype A] [Nonempty I] {p : J → ℚ} {δ : ℚ}
    {x : A → I → J} (h : TypicalCode G p δ x)
    (hs : 0 < p (.inr 0) + p (.inr 1) - 2 * δ) :
    (Fintype.card A : ℚ) ≤
      (9 / (3 + (p (.inr 0) + p (.inr 1) - 2 * δ))) ^ Fintype.card I := by
  classical
  set s := p (.inr 0) + p (.inr 1) - 2 * δ
  set n := Fintype.card I
  have hs' : 0 < s := hs
  have hn : 0 < n := Fintype.card_pos
  have hbase : ∀ a : A, ((3 + s) / 9) ^ n ≤ ∏ i : I, weight (x a i) := by
    intro a
    let s0 := Finset.univ.filter fun i : I => x a i = .inr 0
    let s1 := Finset.univ.filter fun i : I => x a i = .inr 1
    let sR := s0 ∪ s1
    have hd : Disjoint s0 s1 := by
      rw [Finset.disjoint_left]
      intro i h0 h1
      have e := (Finset.mem_filter.mp h0).2.symm.trans (Finset.mem_filter.mp h1).2
      exact (by decide : (0 : Fin 2) ≠ 1) (Sum.inr.inj e)
    set k := sR.card
    have hk_ge : s ≤ (k : ℚ) / (n : ℚ) := by
      have h0 := (abs_le.mp (h.2 a (.inr 0))).1
      have h1 := (abs_le.mp (h.2 a (.inr 1))).1
      have hcard : (k : ℚ) = (s0.card : ℚ) + (s1.card : ℚ) := by
        exact_mod_cast Finset.card_union_of_disjoint hd
      rw [hcard, add_div]
      change s ≤ EmpFreq (x a) (.inr 0) + EmpFreq (x a) (.inr 1)
      dsimp only [s]
      linarith only [h0, h1]
    have hprod : ∏ i : I, weight (x a i) = (1 / 3 : ℚ) ^ n * (3 / 2 : ℚ) ^ k := by
      have hpt (i : I) : weight (x a i) = (1 / 3 : ℚ) * (if i ∈ sR then (3 / 2 : ℚ) else 1) := by
        by_cases hi : i ∈ sR
        · rw [if_pos hi]
          rcases Finset.mem_union.mp hi with h0 | h1
          · rw [(Finset.mem_filter.mp h0).2]; norm_num [weight]
          · rw [(Finset.mem_filter.mp h1).2]; norm_num [weight]
        · rw [if_neg hi]
          cases hx : x a i with
          | inl v => norm_num [weight]
          | inr j =>
            exfalso; apply hi; fin_cases j
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
      calc
        ∏ i : I, weight (x a i)
            = ∏ i : I, (1 / 3 : ℚ) * (if i ∈ sR then (3 / 2 : ℚ) else 1) :=
              Finset.prod_congr rfl fun i _ => hpt i
        _ = (∏ _i : I, (1 / 3 : ℚ)) * (∏ i : I, if i ∈ sR then (3 / 2 : ℚ) else 1) :=
              Finset.prod_mul_distrib
        _ = (1 / 3 : ℚ) ^ n * (3 / 2 : ℚ) ^ k := by
              rw [Finset.prod_const, Finset.card_univ, Finset.prod_ite,
                Finset.prod_const, Finset.prod_const_one, mul_one]
              have hf : (Finset.univ.filter fun i : I => i ∈ sR) = sR := by ext i; simp
              rw [hf]
    have hnq : (0 : ℚ) < n := Nat.cast_pos.mpr hn
    have hdiv : (k : ℚ) / (3 * (n : ℚ)) = ((k : ℚ) / (n : ℚ)) / 3 := by
      field_simp
    have hsle : (3 + s) / 3 ≤ 1 + (k : ℚ) / (3 * (n : ℚ)) := by
      rw [hdiv]
      linarith only [hk_ge]
    have hpow : ((3 + s) / 3) ^ n ≤ (3 / 2 : ℚ) ^ k :=
      le_trans (qpow_mono (by positivity) hsle n) (bernoulli_three_halves n k hn)
    rw [hprod]
    calc
      ((3 + s) / 9) ^ n = (1 / 3 : ℚ) ^ n * ((3 + s) / 3) ^ n := by
        rw [← mul_pow]; congr 1; ring
      _ ≤ (1 / 3 : ℚ) ^ n * (3 / 2 : ℚ) ^ k :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
  have hsum : (Fintype.card A : ℚ) * ((3 + s) / 9) ^ n ≤ 1 := by
    calc
      (Fintype.card A : ℚ) * ((3 + s) / 9) ^ n = ∑ _a : A, ((3 + s) / 9) ^ n := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ a : A, ∏ i : I, weight (x a i) := Finset.sum_le_sum fun a _ => hbase a
      _ ≤ 1 := repG.kraft I A x h.1
  have hinv : ((3 + s) / 9) ^ n * (9 / (3 + s)) ^ n = 1 := by
    rw [← mul_pow]
    have hp : 0 < 3 + s := by linarith only [hs']
    have h1 : (3 + s) / 9 * (9 / (3 + s)) = 1 := by
      field_simp
    rw [h1, one_pow]
  have hfin := mul_le_mul_of_nonneg_right hsum (by positivity : (0 : ℚ) ≤ (9 / (3 + s)) ^ n)
  rw [mul_assoc, hinv, mul_one, one_mul] at hfin
  exact hfin

lemma rate_endpoint {I A : Type} [Fintype I] [Fintype A] {p : J → ℚ} {δ : ℚ}
    {x : A → I → J} (h : TypicalCode G p δ x)
    (hp : 1 ≤ p (.inr 0) + p (.inr 1) - 2 * δ) :
    Fintype.card A ≤ 2 ^ Fintype.card I := by
  classical
  have allR (a : A) (i : I) : ∃ j, x a i = Sum.inr j := by
    let s (j : Fin 2) := Finset.univ.filter fun k => x a k = Sum.inr j
    have hd : Disjoint (s 0) (s 1) := by
      rw [Finset.disjoint_left]
      intro k h0 h1
      have e := (Finset.mem_filter.mp h0).2.symm.trans (Finset.mem_filter.mp h1).2
      exact (by decide : (0 : Fin 2) ≠ 1) (Sum.inr.inj e)
    have hi : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
    have h0 := abs_le.mp (h.2 a (.inr 0))
    have h1 := abs_le.mp (h.2 a (.inr 1))
    have e : (1 : ℚ) ≤ ((s 0).card : ℚ) / Fintype.card I +
        ((s 1).card : ℚ) / Fintype.card I := by
      change 1 ≤ EmpFreq (x a) (.inr 0) + EmpFreq (x a) (.inr 1)
      linarith
    rw [← add_div, le_div_iff₀ (by positivity), one_mul] at e
    have ec : Fintype.card I ≤ (s 0 ∪ s 1).card := by
      rw [Finset.card_union_of_disjoint hd]; exact_mod_cast e
    have eu : s 0 ∪ s 1 = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa using ec)
    have hm : i ∈ s 0 ∪ s 1 := by rw [eu]; simp
    rcases Finset.mem_union.mp hm with h' | h'
    · exact ⟨0, (Finset.mem_filter.mp h').2⟩
    · exact ⟨1, (Finset.mem_filter.mp h').2⟩
  choose y hy using allR
  have inj : Function.Injective y := by
    intro a b e
    by_contra ne
    obtain ⟨i, hi⟩ := h.1 a b ne
    rw [hy, hy, e] at hi
    exact hi rfl
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective y inj

lemma matching (m : ℕ) (hm : 0 < m) :
    ∃ (A : Type) (_ : Fintype A) (x : A → (Fin 2 × Fin m) → J),
      TypicalCode G binaryP 0 x ∧ 2 ^ (2 * m) ≤ Fintype.card A * (m + 1) ^ 2 := by
  classical
  let f (u : Fin m → Fin 2) : Fin (m + 1) :=
    ⟨(Finset.univ.filter fun i => u i = 0).card, Nat.lt_succ_of_le (by
      simpa using Finset.card_le_univ (Finset.univ.filter fun i => u i = 0))⟩
  let F (z : Fin (m + 1)) := {u // f u = z}
  obtain ⟨z, _, hz⟩ := Finset.exists_max_image Finset.univ
    (fun z => Fintype.card (F z)) Finset.univ_nonempty
  have size : 2 ^ m ≤ (m + 1) * Fintype.card (F z) := by
    have e := Fintype.card_congr (Equiv.sigmaFiberEquiv f).symm
    rw [Fintype.card_sigma] at e
    change Fintype.card (Fin m → Fin 2) =
      ∑ j : Fin (m + 1), Fintype.card (F j) at e
    have b : (∑ j : Fin (m + 1), Fintype.card (F j)) ≤
        ∑ _j : Fin (m + 1), Fintype.card (F z) :=
      Finset.sum_le_sum fun j hj => hz j hj
    rw [← e, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at b
    simpa only [Fintype.card_fun, Fintype.card_fin] using b
  let x (a : F z × F z) (i : Fin 2 × Fin m) : J :=
    .inr (if i.1 = 0 then a.1.1 i.2 else 1 - a.2.1 i.2)
  have flip_inj : ∀ u v : Fin 2, 1 - u = 1 - v → u = v := by decide
  have h01 : (1 : Fin 2) ≠ 0 := by decide
  have flip0 (j : Fin 2) : (1 - j = 0) ↔ (j = 1) := by fin_cases j <;> decide
  have flip1 (j : Fin 2) : (1 - j = 1) ↔ (j = 0) := by fin_cases j <;> decide
  refine ⟨F z × F z, inferInstance, x, ⟨?_, ?_⟩, ?_⟩
  · intro a b ne
    by_contra hn
    apply ne
    apply Prod.ext <;> apply Subtype.ext <;> funext i
    · exact Classical.byContradiction fun e => hn ⟨(0, i), e⟩
    · have e : 1 - a.2.1 i = 1 - b.2.1 i :=
        Classical.byContradiction fun h => hn ⟨(1, i), h⟩
      exact flip_inj _ _ e
  · intro a v
    have e0 : (∑ i : Fin m, if a.1.1 i = 0 then 1 else 0) =
              (∑ i : Fin m, if a.2.1 i = 0 then 1 else 0) := by
      have h := congrArg Fin.val (a.1.2.trans a.2.2.symm)
      simpa only [f, Finset.card_filter] using h
    have cnt (u : Fin m → Fin 2) :
        (∑ i : Fin m, if u i = 0 then 1 else 0) + (∑ i : Fin m, if u i = 1 then 1 else 0) = m := by
      rw [← Finset.sum_add_distrib]
      have t (i : Fin m) : (if u i = 0 then 1 else 0) + (if u i = 1 then 1 else 0) = 1 := by
        generalize u i = b; fin_cases b <;> decide
      simp [t]
    have count (j : Fin 2) :
        (Finset.univ.filter fun i : Fin 2 × Fin m => x a i = Sum.inr j).card = m := by
      rw [Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_two]
      simp only [x, Sum.inr.injEq, ↓reduceIte, if_neg h01]
      have hj : j = 0 ∨ j = 1 := by omega
      rcases hj with rfl | rfl
      · simp only [flip0]
        rw [e0]
        exact cnt a.2.1
      · simp only [flip1]
        rw [← e0, add_comm]
        exact cnt a.1.1
    cases v with
    | inl v => simp [EmpFreq, x, binaryP]
    | inr j =>
      unfold EmpFreq
      rw [count]
      have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
      change |(m : ℚ) / (Fintype.card (Fin 2 × Fin m) : ℚ) - 1 / 2| ≤ 0
      simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
      have eq0 : (m : ℚ) / (2 * (m : ℚ)) - 1 / 2 = 0 := by
        field_simp; ring
      rw [eq0, abs_zero]
  · rw [Fintype.card_prod, mul_comm 2 m, pow_mul]
    calc
      _ ≤ ((m + 1) * Fintype.card (F z)) ^ 2 :=
        Nat.pow_le_pow_left size 2
      _ = _ := by ring

/-! ### Tilted Lovász handle (positive-tolerance drop `< 80/3`) & Haemers `7/9` drop on `Par S B` -/

def uS (v : X) (i : Fin 9) : ℚ := raw (.inl v) i.val

private lemma uS_gram (u v : X) :
    ∑ i : Fin 9, d i * uS u i * uS v i = (3 / 2 : ℚ) * (1 - (L_int u v : ℚ)) := by
  have h : ∑ i : Fin 9, d i * uS u i * uS v i = (Z (.inl u) (.inl v) : ℚ) / 24 := by
    norm_num [Fin.sum_univ_succ, d, uS, Z, Fin.val_succ]
    ring
  rw [h, zS]; push_cast; ring

private lemma uS_e0 (v : X) :
    ∑ i : Fin 9, d i * (if i = 0 then (1 : ℚ) else 0) * uS v i = 1 := by
  norm_num [Fin.sum_univ_succ, d, uS, raw]

def hTilt (i : Fin 9) : ℚ :=
  (13 / 17 : ℚ) * (if i = 0 then 1 else 0) + (10 / 51 : ℚ) * uS 0 i

def αTilt (v : X) : ℚ :=
  (13 / 17 : ℚ) + (10 / 51 : ℚ) * ((3 / 2 : ℚ) * (1 - (L_int 0 v : ℚ)))

def wTilt (v : X) : ℚ := (αTilt v) ^ 2 / 3

private lemma hTilt_uS (v : X) : ∑ i : Fin 9, d i * hTilt i * uS v i = αTilt v := by
  have h (i : Fin 9) : d i * hTilt i * uS v i =
      (13 / 17 : ℚ) * (d i * (if i = 0 then (1 : ℚ) else 0) * uS v i) +
      (10 / 51 : ℚ) * (d i * uS 0 i * uS v i) := by unfold hTilt; ring
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, uS_e0, uS_gram]
  unfold αTilt; ring

def repSTilt : Rep S wTilt (Fin 9) where
  d := d
  h := hTilt
  vec v i := (αTilt v / 3) * uS v i
  dn := repG.dn
  hn := by
    have he0 : ∑ i : Fin 9, d i * (if i = 0 then (1 : ℚ) else 0) *
        (if i = 0 then (1 : ℚ) else 0) = 1 := by
      norm_num [Fin.sum_univ_succ, d]
    have h (i : Fin 9) : d i * hTilt i * hTilt i =
        (13 / 17 : ℚ) ^ 2 * (d i * (if i = 0 then (1 : ℚ) else 0) * (if i = 0 then (1 : ℚ) else 0)) +
        2 * (13 / 17 : ℚ) * (10 / 51 : ℚ) * (d i * (if i = 0 then (1 : ℚ) else 0) * uS 0 i) +
        (10 / 51 : ℚ) ^ 2 * (d i * uS 0 i * uS 0 i) := by unfold hTilt; ring
    simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, he0, uS_e0, uS_gram, diagL]
    norm_num
  handle v := by
    have h (i : Fin 9) : d i * hTilt i * ((αTilt v / 3) * uS v i) =
        (αTilt v / 3) * (d i * hTilt i * uS v i) := by ring
    simp_rw [h, ← Finset.mul_sum, hTilt_uS]
    unfold wTilt; ring
  diag v := by
    have h (i : Fin 9) : d i * ((αTilt v / 3) * uS v i) * ((αTilt v / 3) * uS v i) =
        (αTilt v / 3) ^ 2 * (d i * uS v i * uS v i) := by ring
    simp_rw [h, ← Finset.mul_sum, uS_gram, diagL]
    push_cast; unfold wTilt; ring
  orth u v huv := by
    have h (i : Fin 9) : d i * ((αTilt u / 3) * uS u i) * ((αTilt v / 3) * uS v i) =
        (αTilt u / 3) * (αTilt v / 3) * (d i * uS u i * uS v i) := by ring
    change L_int u v = 1 at huv
    simp_rw [h, ← Finset.mul_sum, uS_gram, huv]
    norm_num

private lemma wTilt_ge_S {v : X} (hv : S 0 v) : (5 / 27 : ℚ) ≤ wTilt v := by
  change L_int 0 v = 1 at hv
  unfold wTilt αTilt
  rw [hv]
  norm_num

private lemma wTilt_ge_notS {v : X} (hv : ¬ S 0 v) : (10 / 27 : ℚ) ≤ wTilt v := by
  by_cases h0 : v = 0
  · subst h0; unfold wTilt αTilt; rw [diagL]; norm_num
  · have hb : B 0 v := (complement 0 v (Ne.symm h0)).resolve_left hv
    unfold wTilt αTilt; rw [hb.2]; norm_num

lemma card_N0 : N0.card = 10 := by decide +kernel

lemma sum_p0 : ∑ v : X, p0 v = 1 := by
  have h1 : (Finset.univ.filter (fun v : X => ¬ S 0 v)).card = 17 := by decide +kernel
  unfold p0
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, h1, nsmul_eq_mul]
  norm_num

lemma sum_q0 : ∑ v : X, q0 v = 1 := by
  unfold q0
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
  change N0.card • (1 / 10 : ℚ) = 1
  rw [card_N0, nsmul_eq_mul]
  norm_num

lemma disjoint_p0_q0 : ∀ v : X, min (p0 v) (q0 v) = 0 := by
  intro v; unfold p0 q0; split_ifs <;> norm_num

lemma sum_N0_p0 : ∑ v ∈ N0, p0 v = 0 :=
  Finset.sum_eq_zero fun v hv => by simp only [p0, if_pos (Finset.mem_filter.mp hv).2]

lemma rate_Par_S_B_tilt {I A : Type} [Fintype I] [Fintype A] [Nonempty I]
    {p : X → ℚ} {δ : ℚ} {x : A → I → X × X}
    (hx : Code (Par S B) x) (ht : ∀ a, LinfTypical p δ (fun i => (x a i).1))
    (hp : ∑ v ∈ N0, p v + 10 * δ ≤ 1 / 8) :
    (Fintype.card A : ℚ) ≤ (80 / 3 : ℚ) ^ Fintype.card I := by
  classical
  have K' := colored repSTilt.kraft color proper (fun _ => 1 / 9) (by intro; norm_num) sum_const_fin9
  set n := Fintype.card I
  have hn : 0 < n := Fintype.card_pos
  have hbase : ∀ a : A, (3 / 80 : ℚ) ^ n ≤ ∏ i : I, (wTilt (x a i).1 * (1 / 9 : ℚ)) := by
    intro a
    let sS := Finset.univ.filter fun i : I => S 0 (x a i).1
    set k := sS.card
    have hk_eq : (k : ℚ) / (n : ℚ) = ∑ v ∈ N0, EmpFreq (fun i => (x a i).1) v := by
      let fiber (v : X) := Finset.univ.filter fun i : I => (x a i).1 = v
      have hbi : sS = N0.biUnion fiber := by
        ext i
        simp only [sS, N0, fiber, Finset.mem_biUnion, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · intro hi
          exact ⟨(x a i).1, hi, rfl⟩
        · rintro ⟨v, hv, he⟩
          rw [he]
          exact hv
      have hc : sS.card = ∑ v ∈ N0, (fiber v).card := by
        rw [hbi]
        refine Finset.card_biUnion ?_
        intro u _ v _ huv
        rw [Function.onFun, Finset.disjoint_left]
        intro i hu hv
        have eu : (x a i).1 = u := (Finset.mem_filter.mp hu).2
        have ev : (x a i).1 = v := (Finset.mem_filter.mp hv).2
        exact huv (eu.symm.trans ev)
      change (sS.card : ℚ) / (n : ℚ) =
        ∑ v ∈ N0, ((fiber v).card : ℚ) / (n : ℚ)
      rw [← Finset.sum_div, hc, Nat.cast_sum]
    have hk_le : (k : ℚ) / (n : ℚ) ≤ 1 / 8 := by
      rw [hk_eq]
      have hsum : ∑ v ∈ N0, EmpFreq (fun i => (x a i).1) v ≤ ∑ v ∈ N0, (p v + δ) :=
        Finset.sum_le_sum fun v _ => by linarith [(abs_le.mp (ht a v)).2]
      rw [Finset.sum_add_distrib, Finset.sum_const, card_N0, nsmul_eq_mul] at hsum
      have hten : ((10 : ℕ) : ℚ) = 10 := by norm_num
      rw [hten] at hsum
      exact hsum.trans hp
    have hk8_q : ((8 * k : ℕ) : ℚ) ≤ (n : ℚ) := by
      have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn
      rw [div_le_iff₀ hn_pos] at hk_le
      push_cast; linarith
    have hk8 : 8 * k ≤ n := by exact_mod_cast hk8_q
    have hprod_le : (10 / 243 : ℚ) ^ n * (1 / 2 : ℚ) ^ k ≤
        ∏ i : I, (wTilt (x a i).1 * (1 / 9 : ℚ)) := by
      have hpt (i : I) : (10 / 243 : ℚ) * (if i ∈ sS then (1 / 2 : ℚ) else 1) ≤
          wTilt (x a i).1 * (1 / 9 : ℚ) := by
        by_cases hi : i ∈ sS
        · rw [if_pos hi]; linarith [wTilt_ge_S (Finset.mem_filter.mp hi).2]
        · rw [if_neg hi]
          have hns : ¬ S 0 (x a i).1 := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          linarith [wTilt_ge_notS hns]
      have heq : ∏ i : I, ((10 / 243 : ℚ) * (if i ∈ sS then (1 / 2 : ℚ) else 1)) =
          (10 / 243 : ℚ) ^ n * (1 / 2 : ℚ) ^ k := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_ite,
          Finset.prod_const, Finset.prod_const_one, mul_one]
        have hf : (Finset.univ.filter fun i : I => i ∈ sS) = sS := by ext i; simp
        rw [hf]
      rw [← heq]
      refine qprod_le_qprod (fun i _ => ?_) (fun i _ => hpt i)
      split_ifs <;> norm_num
    have h2 : (2 : ℚ) ^ k ≤ (800 / 729 : ℚ) ^ n := by
      calc
        (2 : ℚ) ^ k ≤ ((800 / 729 : ℚ) ^ 8) ^ k := qpow_mono (by norm_num) (by norm_num) k
        _ = (800 / 729 : ℚ) ^ (8 * k) := by rw [← pow_mul]
        _ ≤ (800 / 729 : ℚ) ^ n := qpow_right_mono (by norm_num) hk8
    have hmul : (3 / 80 : ℚ) ^ n * (2 : ℚ) ^ k ≤ (10 / 243 : ℚ) ^ n := by
      calc
        (3 / 80 : ℚ) ^ n * (2 : ℚ) ^ k ≤ (3 / 80 : ℚ) ^ n * (800 / 729 : ℚ) ^ n :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = ((3 / 80 : ℚ) * (800 / 729 : ℚ)) ^ n := by rw [← mul_pow]
        _ = (10 / 243 : ℚ) ^ n := by norm_num
    have hstep := mul_le_mul_of_nonneg_right hmul (by positivity : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ k)
    have hcancel : (2 : ℚ) ^ k * (1 / 2 : ℚ) ^ k = 1 := by rw [← mul_pow]; norm_num
    rw [mul_assoc, hcancel, mul_one] at hstep
    exact le_trans hstep hprod_le
  have hsum : (Fintype.card A : ℚ) * (3 / 80 : ℚ) ^ n ≤ 1 := by
    calc
      (Fintype.card A : ℚ) * (3 / 80 : ℚ) ^ n = ∑ _a : A, (3 / 80 : ℚ) ^ n := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ a : A, ∏ i : I, (wTilt (x a i).1 * (1 / 9 : ℚ)) :=
        Finset.sum_le_sum fun a _ => hbase a
      _ ≤ 1 := K' I A x hx
  have hinv : (3 / 80 : ℚ) ^ n * (80 / 3 : ℚ) ^ n = 1 := by rw [← mul_pow]; norm_num
  have hfin := mul_le_mul_of_nonneg_right hsum (by positivity : (0 : ℚ) ≤ (80 / 3 : ℚ) ^ n)
  rw [mul_assoc, hinv, mul_one, one_mul] at hfin
  exact hfin

lemma support {V I : Type} [DecidableEq V] [Fintype I] [Nonempty I]
    {p : V → ℚ} {u : I → V} (h : LinfTypical p 0 u)
    {P : V → Prop} (hp : ∀ v, ¬P v → p v = 0) (i : I) : P (u i) := by
  by_contra hn
  have e := h (u i)
  rw [hp _ hn, sub_zero] at e
  have hc : 0 < (Finset.univ.filter fun j => u j = u i).card :=
    Finset.card_pos.mpr ⟨i, by simp⟩
  have hi : 0 < Fintype.card I := Fintype.card_pos
  have pos : 0 < EmpFreq u (u i) := by unfold EmpFreq; positivity
  rw [abs_of_pos pos] at e
  exact (not_lt_of_ge e) pos

theorem quantified_typical_exponential_rate_loss :
    (∀ (I A : Type) [Fintype I] [Fintype A] [Nonempty I] (p : J → ℚ) (δ : ℚ) (x : A → I → J),
      TypicalCode G p δ x → 0 < p (.inr 0) + p (.inr 1) - 2 * δ →
      (Fintype.card A : ℚ) ≤
        (9 / (3 + (p (.inr 0) + p (.inr 1) - 2 * δ))) ^ Fintype.card I ∧
      9 / (3 + (p (.inr 0) + p (.inr 1) - 2 * δ)) < 3) ∧
    (∀ (I A : Type) [Fintype I] [Fintype A] (p : J → ℚ) (δ : ℚ) (x : A → I → J),
      TypicalCode G p δ x → 1 ≤ p (.inr 0) + p (.inr 1) - 2 * δ →
      Fintype.card A ≤ 2 ^ Fintype.card I) ∧
    (∀ m : ℕ, 0 < m → ∃ (A : Type) (_ : Fintype A) (x : A → (Fin 2 × Fin m) → J),
      TypicalCode G binaryP 0 x ∧ 2 ^ (2 * m) ≤ Fintype.card A * (m + 1) ^ 2) ∧
    (∀ (I A : Type) [Fintype I] [Fintype A] [Nonempty I] (p : X → ℚ) (δ : ℚ) (x : A → I → X × X),
      Code (Par S B) x → (∀ a, LinfTypical p δ (fun i => (x a i).1)) →
      ∑ v ∈ N0, p v + 10 * δ ≤ 1 / 8 →
      (Fintype.card A : ℚ) ≤ (80 / 3 : ℚ) ^ Fintype.card I) ∧
    ((80 / 3 : ℚ) < 27 ∧ ∑ v, p0 v = 1 ∧ ∑ v, q0 v = 1 ∧
      (∀ v, min (p0 v) (q0 v) = 0) ∧ ∑ v ∈ N0, p0 v + 10 * (1 / 80 : ℚ) ≤ 1 / 8) ∧
    ((21 : ℚ) / 27 = 7 / 9 ∧ 21 < 27) ∧
    (∀ (I A : Type) [Fintype I] [Fintype A] [Nonempty I] (p : X → ℚ) (x : A → I → X × X),
      Code (Par S B) x → (∀ a, LinfTypical p 0 (fun i => (x a i).1)) →
      (∀ v, ¬W11 v → p v = 0) → Fintype.card A ≤ 21 ^ Fintype.card I) := by
  refine ⟨?_, fun _ _ _ _ _ _ _ h hp => rate_endpoint h hp, matching,
    fun _ _ _ _ _ _ _ _ hx ht hp => rate_Par_S_B_tilt hx ht hp, ?_, by norm_num, ?_⟩
  · intro I A _ _ _ p δ x h hs
    refine ⟨rate_mixed h hs, ?_⟩
    rw [div_lt_iff₀ (by linarith)]
    linarith
  · refine ⟨by norm_num, sum_p0, sum_q0, disjoint_p0_q0, ?_⟩
    rw [sum_N0_p0]; norm_num
  · intro I A _ _ _ p x hx ht hp
    exact haemers_W11_Par_S_B_21 hx fun a i => support (ht a) hp i

end CharpenayZeroError
