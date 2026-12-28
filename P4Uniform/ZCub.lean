import P4Uniform.ZAct
import P4Uniform.ZGau

/-!
# The cubic form and the remainder in whitened coordinates
-/

open Quaternion Finset

namespace P4.Tor
variable {n t : ℕ} [NeZero n] [NeZero t]

/-- The constant of all the bounds. -/
noncomputable def KT : ℝ := 3 ^ 12

noncomputable abbrev N1 (x : X1 n t) : ℝ := Nsq m0 (k1 n t) x

theorem N1_nonneg (x : X1 n t) : 0 ≤ N1 x := by unfold N1; rw [Nsq_one]; positivity

theorem Ec_le_N1 (c j : Fin 3) (x : X1 n t) : Ec c (fun y => Lw c (j, y) x) ≤ N1 x := by
  unfold N1; rw [← El_Lw c x]
  exact single_le_sum (f := fun j => Ec c fun y => Lw c (j, y) x) (fun _ _ => Ec_nonneg _ _) (mem_univ j)

theorem Lw_sup (hnt : n ≤ t) (c : Fin 3) (e : Lk n t) (x : X1 n t) : Lw c e x ^ 2 ≤ 162 * N1 x :=
  (c_sup hnt c (fun y => Lw c (e.1, y) x) e.2).trans (mul_le_mul_of_nonneg_left (Ec_le_N1 c e.1 x) (by norm_num))

theorem Lw_two (c j : Fin 3) (x : X1 n t) : ∑ y, Lw c (j, y) x ^ 2 ≤ (n : ℝ) ^ 2 * Ec c (fun y => Lw c (j, y) x) := c_two c _

theorem Lw_four (hnt : n ≤ t) (c j : Fin 3) (x : X1 n t) : ∑ y, Lw c (j, y) x ^ 4 ≤ 3 ^ 8 * n * N1 x ^ 2 :=
  (c_four hnt c fun y => Lw c (j, y) x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Ec_nonneg _ _) (Ec_le_N1 c j x) 2) (by positivity))

/-- A functional bounded by the form has bounded coefficients. -/
theorem coef_le (l : X1 n t →ₗ[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, l x ^ 2 ≤ C * N1 x) : ∑ k, l (Pi.single k 1) ^ 2 ≤ C := by
  classical
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ k, l (Pi.single k 1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : X1 n t, x = fun k => l (Pi.single k 1) := ⟨_, rfl⟩
  have e : l x = S := by
    have : x = ∑ k, x k • Pi.single k (1 : ℝ) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [this, map_sum, hS]
    exact sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul, hx, sq]
  have f : N1 x = S := by
    unfold N1; rw [Nsq_one, hS, hx]; simp
  have := h x
  rw [e, f] at this
  have S0 : 0 ≤ S := by rw [hS]; positivity
  rw [← hS]
  by_contra q
  push Not at q
  nlinarith

theorem N1_all (x : X1 n t) : ∑ k, x k ^ 2 = N1 x := by unfold N1; rw [Nsq_one]; simp

/-- The pairs of directions. -/
def pr1 : Fin 3 → Fin 3 := ![0, 0, 1]
def pr2 : Fin 3 → Fin 3 := ![1, 2, 2]

/-- Shifted link functional. -/
noncomputable def Ls (c i j : Fin 3) (y : Tx n t) : X1 n t →ₗ[ℝ] ℝ := sc i c y • Lw c (j, y + es i)

theorem Ls_ap (c i j : Fin 3) (y : Tx n t) (x : X1 n t) : Ls c i j y x = sc i c y * Lw c (j, y + es i) x := rfl

theorem Ls_sq (c i j : Fin 3) (y : Tx n t) (x : X1 n t) : Ls c i j y x ^ 2 = Lw c (j, y + es i) x ^ 2 := by
  rw [Ls_ap, mul_pow, sc_sq, one_mul]

theorem Ls_four (c i j : Fin 3) (y : Tx n t) (x : X1 n t) : Ls c i j y x ^ 4 = Lw c (j, y + es i) x ^ 4 := by
  rw [show Ls c i j y x ^ 4 = (Ls c i j y x ^ 2) ^ 2 by ring, Ls_sq]; ring

/-- Index of the cubic form. -/
abbrev Ix (n t : ℕ) := (Fin 3 × Bool) × Tx n t

noncomputable def fz (c : Fin 3) (i : Ix n t) : X1 n t →ₗ[ℝ] ℝ :=
  (Ls c (pr1 i.1.1) (pr2 i.1.1) i.2 - Lw c (pr2 i.1.1, i.2)) - (Ls c (pr2 i.1.1) (pr1 i.1.1) i.2 - Lw c (pr1 i.1.1, i.2))
noncomputable def fA (c : Fin 3) (i : Ix n t) : X1 n t →ₗ[ℝ] ℝ := if i.1.2 then Lw c (pr1 i.1.1, i.2) else -Lw c (pr2 i.1.1, i.2)
noncomputable def fB (c : Fin 3) (i : Ix n t) : X1 n t →ₗ[ℝ] ℝ := if i.1.2 then Ls c (pr1 i.1.1) (pr2 i.1.1) i.2 else Ls c (pr2 i.1.1) (pr1 i.1.1) i.2

theorem KT_ge : 162 ≤ KT ∧ 1 ≤ KT ∧ 18 * 3 ^ 8 ≤ KT ∧ 36 ≤ KT := by unfold KT; norm_num

theorem fz_sum (c : Fin 3) (x : X1 n t) : ∑ i, fz c i x ^ 2 ≤ KT * N1 x := by
  have E : ∀ i j : Fin 3, ∑ y, (Ls c i j y x - Lw c (j, y) x) ^ 2 ≤ N1 x := fun i j => by
    refine le_trans ?_ (Ec_le_N1 c j x)
    exact single_le_sum (f := fun i => ∑ y, Dc i c (fun y => Lw c (j, y) x) y ^ 2) (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i)
  rw [Fintype.sum_prod_type]
  have one : ∀ p : Fin 3 × Bool, ∑ y, fz c (p, y) x ^ 2 ≤ 4 * N1 x := fun p => by
    have a := E (pr1 p.1) (pr2 p.1); have b := E (pr2 p.1) (pr1 p.1)
    calc _ ≤ ∑ y, (2 * (Ls c (pr1 p.1) (pr2 p.1) y x - Lw c (pr2 p.1, y) x) ^ 2 + 2 * (Ls c (pr2 p.1) (pr1 p.1) y x - Lw c (pr1 p.1, y) x) ^ 2) := sum_le_sum fun y _ => by
          change ((Ls c (pr1 p.1) (pr2 p.1) y x - Lw c (pr2 p.1, y) x) - (Ls c (pr2 p.1) (pr1 p.1) y x - Lw c (pr1 p.1, y) x)) ^ 2 ≤ _
          nlinarith [sq_nonneg ((Ls c (pr1 p.1) (pr2 p.1) y x - Lw c (pr2 p.1, y) x) + (Ls c (pr2 p.1) (pr1 p.1) y x - Lw c (pr1 p.1, y) x))]
      _ ≤ _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]; linarith
  refine (sum_le_sum fun p _ => one p).trans ?_
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
  have := mul_le_mul_of_nonneg_right KT_ge.2.2.2 (N1_nonneg x)
  push_cast; linarith [N1_nonneg x]

theorem fA_sq (hnt : n ≤ t) (c : Fin 3) (i : Ix n t) (x : X1 n t) : fA c i x ^ 2 ≤ KT * N1 x := by
  have h := fun e => (Lw_sup hnt c e x).trans (mul_le_mul_of_nonneg_right KT_ge.1 (N1_nonneg x))
  unfold fA; split_ifs
  · exact h _
  · rw [LinearMap.neg_apply, neg_sq]; exact h _

theorem fB_sq (hnt : n ≤ t) (c : Fin 3) (i : Ix n t) (x : X1 n t) : fB c i x ^ 2 ≤ KT * N1 x := by
  have h := fun e => (Lw_sup hnt c e x).trans (mul_le_mul_of_nonneg_right KT_ge.1 (N1_nonneg x))
  unfold fB; split_ifs <;> rw [Ls_sq] <;> exact h _

theorem sum_six {f : Ix n t → ℝ} {B : ℝ} (h : ∀ p, ∑ y, f (p, y) ≤ B) : ∑ i, f i ≤ 6 * B := by
  rw [Fintype.sum_prod_type]
  refine (sum_le_sum fun p _ => h p).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]; norm_num

theorem six_KT {M : ℝ} (hM : (n : ℝ) ≤ M) (x : X1 n t) : 6 * (3 ^ 8 * n * N1 x ^ 2) ≤ KT * M * N1 x ^ 2 := by
  have a := mul_le_mul (show (6 * 3 ^ 8 : ℝ) ≤ KT by unfold KT; norm_num) hM (Nat.cast_nonneg n) (by unfold KT; positivity)
  have := mul_le_mul_of_nonneg_right a (sq_nonneg (N1 x))
  linarith

theorem fA_four (hnt : n ≤ t) {M : ℝ} (hM : (n : ℝ) ≤ M) (c : Fin 3) (x : X1 n t) : ∑ i, fA c i x ^ 4 ≤ KT * M * N1 x ^ 2 := by
  refine (sum_six fun p => ?_).trans (six_KT hM x)
  unfold fA
  rcases p with ⟨k, b⟩
  cases b
  · simp only [Bool.false_eq_true, if_false, LinearMap.neg_apply]
    refine le_trans (le_of_eq (sum_congr rfl fun y _ => ?_)) (Lw_four hnt c (pr2 k) x)
    exact Even.neg_pow (by decide) _
  · exact Lw_four hnt c (pr1 k) x

theorem fB_four (hnt : n ≤ t) {M : ℝ} (hM : (n : ℝ) ≤ M) (c : Fin 3) (x : X1 n t) : ∑ i, fB c i x ^ 4 ≤ KT * M * N1 x ^ 2 := by
  refine (sum_six fun p => ?_).trans (six_KT hM x)
  have h : ∀ i j, ∑ y, Ls c i j y x ^ 4 ≤ 3 ^ 8 * n * N1 x ^ 2 := fun i j => by
    refine le_trans (le_of_eq ?_) (Lw_four hnt c j x)
    simp only [Ls_four]; exact Equiv.sum_comp (Equiv.addRight (es i)) fun y => Lw c (j, y) x ^ 4
  unfold fB
  rcases p with ⟨k, b⟩
  cases b
  · simpa only [Bool.false_eq_true, if_false] using h (pr2 k) (pr1 k)
  · exact h (pr1 k) (pr2 k)

theorem KT0 : 0 ≤ KT := by unfold KT; positivity

/-- The cubic structure for one order of the colours. -/
noncomputable def QT (hnt : n ≤ t) {M : ℝ} (hM : (n : ℝ) ≤ M) (c1 c2 c3 : Fin 3) : Cub m0 (k1 n t) (Ix n t) KT M where
  z := fz c1
  a := fA c2
  b := fB c3
  e k := Pi.single k 1
  w k x := x k
  ex x := by classical funext j; simp [Finset.sum_apply, Pi.single_apply]
  w2 x := by rw [N1_all]; exact le_mul_of_one_le_left (N1_nonneg x) KT_ge.2.1
  z2 := fz_sum c1
  a2 := fA_sq hnt c2
  b2 := fB_sq hnt c3
  a4 := fA_four hnt hM c2
  b4 := fB_four hnt hM c3
  ae i := coef_le _ KT0 (fA_sq hnt c2 i)
  be i := coef_le _ KT0 (fB_sq hnt c3 i)

/-- The family of cubic structures. -/
noncomputable def QF (hnt : n ≤ t) {M : ℝ} (hM : (n : ℝ) ≤ M) (c : Fin 3) (b : Bool) : Cub m0 (k1 n t) (Ix n t) KT M :=
  if b then QT hnt hM c (c + 1) (c + 2) else QT hnt hM c (c + 2) (c + 1)

/-- The structure of the remainder. -/
noncomputable def qF (hnt : n ≤ t) {M : ℝ} (hM : (n : ℝ) ≤ M) (c : Fin 3) : Qua m0 (k1 n t) (Lk n t) KT M where
  f := Lw c
  f2 e x := (Lw_sup hnt c e x).trans (mul_le_mul_of_nonneg_right KT_ge.1 (N1_nonneg x))
  fs x := by
    rw [Fintype.sum_prod_type]
    refine (sum_le_sum fun j _ => Lw_two c j x).trans ?_
    rw [← mul_sum]
    have e : ∑ j, Ec c (fun y => Lw c (j, y) x) = N1 x := El_Lw c x
    rw [e]
    have : (n : ℝ) ^ 2 ≤ KT * M ^ 2 := (pow_le_pow_left₀ (Nat.cast_nonneg n) hM 2).trans (le_mul_of_one_le_left (sq_nonneg M) KT_ge.2.1)
    exact mul_le_mul_of_nonneg_right this (N1_nonneg x)
  f4 x := by
    rw [Fintype.sum_prod_type]
    refine (sum_le_sum fun j _ => Lw_four hnt c j x).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have p : 0 ≤ 3 ^ 8 * n * N1 x ^ 2 := by positivity
    push_cast; linarith [six_KT hM x]

/-- Components of a product of imaginary quaternions. -/
theorem co_mul {p q : ℍ[ℝ]} (hp : p.re = 0) (hq : q.re = 0) (c : Fin 3) : co c (p * q) = co (c + 1) p * co (c + 2) q - co (c + 2) p * co (c + 1) q := by
  fin_cases c <;> simp [co, hp, hq] <;> ring

open scoped InnerProductSpace in
theorem inner_co {p q : ℍ[ℝ]} (hp : p.re = 0) : ⟪p, q⟫_ℝ = ∑ c, co c p * co c q := by
  rw [Quaternion.inner_def, Fin.sum_univ_three]; simp [co, hp]

/-- **The cubic form of the action in whitened coordinates.** -/
theorem Cu_PF (hnt : n ≤ t) {M : ℝ} (hM : (n : ℝ) ≤ M) (s : X3 n t) : Cu (PsL s).1 = PF (QF hnt hM) s := by
  obtain ⟨a, ha⟩ : ∃ a, a = (PsL s).1 := ⟨_, rfl⟩
  have L : ∀ c e, co c (cq a e) = Lw c e (cl3 c s) := fun c e => by
    rw [ha]; unfold cq; rw [co_iq]; rfl
  have T : ∀ c i j x, co c (Ts sp i (f1 j a) x) = Ls c i j x (cl3 c s) := fun c i j x => by
    rw [co_Ts, f1_ap, L]; rfl
  have r1 : ∀ e, (cq a e).re = 0 := cq_re a
  have r2 : ∀ i j x, (Ts sp i (f1 j a) x).re = 0 := fun i j x => Ts_re (fun x => cq_re a _) _ _
  have one : ∀ k : Fin 3, cu1 a (pr1 k) (pr2 k) = ∑ c : Fin 3, ∑ x, (fz c ((k, true), x) (cl3 c s)) *
      ((Lw (c + 1) (pr1 k, x) (cl3 (c + 1) s) * Ls (c + 2) (pr1 k) (pr2 k) x (cl3 (c + 2) s) - Lw (c + 2) (pr1 k, x) (cl3 (c + 2) s) * Ls (c + 1) (pr1 k) (pr2 k) x (cl3 (c + 1) s))
      - (Lw (c + 1) (pr2 k, x) (cl3 (c + 1) s) * Ls (c + 2) (pr2 k) (pr1 k) x (cl3 (c + 2) s) - Lw (c + 2) (pr2 k, x) (cl3 (c + 2) s) * Ls (c + 1) (pr2 k) (pr1 k) x (cl3 (c + 1) s))) := fun k => by
    unfold cu1
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    have re : (cul a (pr1 k) (pr2 k) x).re = 0 := by unfold cul; simp only [Quaternion.re_sub, r1, r2, sub_zero]
    rw [inner_co re]
    refine sum_congr rfl fun c _ => ?_
    congr 1
    · unfold cul; rw [co_sub, co_sub, co_sub, T, T, L, L]; rfl
    · unfold bra; rw [co_im, co_sub, co_mul (r1 _) (r2 _ _ _), co_mul (r1 _) (r2 _ _ _)]; simp only [L, T]
  have e : Cu a = ∑ k, cu1 a (pr1 k) (pr2 k) := by rw [Fin.sum_univ_three]; rfl
  rw [← ha, e]
  simp only [one]
  rw [sum_comm]
  unfold PF
  refine sum_congr rfl fun c _ => ?_
  have S : ∀ f : Ix n t → ℝ, ∑ i, f i = ∑ k : Fin 3, ∑ x, (f ((k, true), x) + f ((k, false), x)) := fun f => by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_bool, sum_add_distrib]
  change _ = ∑ i, fz c i (cl3 c s) * fA (c + 1) i (cl3 (c + 1) s) * fB (c + 2) i (cl3 (c + 2) s)
    - ∑ i, fz c i (cl3 c s) * fA (c + 2) i (cl3 (c + 2) s) * fB (c + 1) i (cl3 (c + 1) s)
  rw [S, S, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  have z : fz c (((k, false), x) : Ix n t) = fz c ((k, true), x) := rfl
  rw [z]
  simp only [fA, fB, if_true, Bool.false_eq_true, if_false, LinearMap.neg_apply]
  ring

theorem cards {M : ℝ} (hM : (n : ℝ) ≤ M) (tM : (t : ℝ) ≤ M) : (Fintype.card (Ix n t) : ℝ) ≤ KT * M ^ 3 ∧ (Fintype.card (Lk n t) : ℝ) ≤ KT * M ^ 3 ∧
    (Fintype.card ((Empty × Fin 3) ⊕ ((Empty × Fin 3) ⊕ (Fin (Nm n t) × Fin 3))) : ℝ) ≤ KT * M ^ 3 := by
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have M0 := n0.trans hM
  have h : 24 * ((n : ℝ) * (n * t)) ≤ KT * M ^ 3 := by
    have a : (n : ℝ) * (n * t) ≤ M * (M * M) := by gcongr
    have c : (24 : ℝ) * M ^ 3 ≤ KT * M ^ 3 := mul_le_mul_of_nonneg_right (by unfold KT; norm_num) (pow_nonneg (n0.trans hM) 3)
    linarith
  have p : 0 ≤ (n : ℝ) * (n * t) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, ZMod.card]; push_cast; linarith
  · simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card]; push_cast; linarith
  · have q : (Fintype.card (Tx n t) : ℝ) = n * (n * t) := by simp only [Fintype.card_prod, ZMod.card]; push_cast; ring
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_empty]; push_cast; rw [q]; linarith

end P4.Tor
