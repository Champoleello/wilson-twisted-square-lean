import P4Uniform.ZWhite
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Eigenvalues of the twisted Laplacian of one colour
-/

open Finset Complex

namespace P4.Tor

/-- Twisted characters in one direction: `exp (2 π i (k + θ) / n)`. -/
noncomputable def ze (n : ℕ) (θ : ℝ) (k : ZMod n) : ℂ := Complex.exp (2 * Real.pi * I * ((k.val : ℂ) + θ) / n)

set_option linter.unusedSectionVars false
variable {n : ℕ} [NeZero n]

theorem ze_norm (θ : ℝ) (k : ZMod n) : ‖ze n θ k‖ = 1 := by
  have : 2 * Real.pi * I * ((k.val : ℂ) + θ) / n = ((2 * Real.pi * (k.val + θ) / n : ℝ) : ℂ) * I := by push_cast; ring
  unfold ze; rw [this, Complex.norm_exp_ofReal_mul_I]

theorem ze_conj (θ : ℝ) (k : ZMod n) : (starRingEnd ℂ) (ze n θ k) * ze n θ k = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ze_norm]; norm_num

theorem ze_pow (θ : ℝ) (k : ZMod n) : ze n θ k ^ n = Complex.exp (2 * Real.pi * I * θ) := by
  have n0 : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  unfold ze
  rw [← Complex.exp_nat_mul, show (n : ℂ) * (2 * Real.pi * I * ((k.val : ℂ) + θ) / n) = 2 * Real.pi * I * θ + k.val * (2 * Real.pi * I) by field_simp; ring,
    Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- Orthogonality in one direction. -/
theorem ze_orth (θ : ℝ) (a b : ZMod n) : ∑ k, ze n θ k ^ a.val * (starRingEnd ℂ) (ze n θ k ^ b.val) = if a = b then (n : ℂ) else 0 := by
  have n0 : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  split_ifs with h
  · subst h
    have : ∀ k, ze n θ k ^ a.val * (starRingEnd ℂ) (ze n θ k ^ a.val) = 1 := fun k => by
      rw [map_pow, ← mul_pow, mul_comm, ze_conj, one_pow]
    rw [sum_congr rfl fun k _ => this k, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  · obtain ⟨w, hw⟩ : ∃ w : ℂ, w = Complex.exp (2 * Real.pi * I * ((a.val : ℂ) - b.val) / n) := ⟨_, rfl⟩
    have e : ∀ k : ZMod n, ze n θ k ^ a.val * (starRingEnd ℂ) (ze n θ k ^ b.val) = Complex.exp (2 * Real.pi * I * θ * ((a.val : ℂ) - b.val) / n) * w ^ k.val := fun k => by
      have c : (starRingEnd ℂ) (ze n θ k) = Complex.exp (-(2 * Real.pi * I * ((k.val : ℂ) + θ) / n)) := by
        rw [Complex.exp_neg]; exact eq_inv_of_mul_eq_one_left (ze_conj θ k)
      rw [map_pow, c, hw, ze, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; ring
    simp only [e]
    rw [← mul_sum]
    have s : ∑ k : ZMod n, w ^ k.val = ∑ k ∈ range n, w ^ k := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne n)).symm⟩
      exact Fin.sum_univ_eq_sum_range (fun k => w ^ k) (m + 1)
    have w1 : w ^ n = 1 := by
      rw [hw, ← Complex.exp_nat_mul, show (n : ℂ) * (2 * Real.pi * I * ((a.val : ℂ) - b.val) / n) = ((a.val - b.val : ℤ) : ℂ) * (2 * Real.pi * I) by push_cast; field_simp]
      exact Complex.exp_int_mul_two_pi_mul_I _
    have w2 : w ≠ 1 := fun q => by
      rw [hw, Complex.exp_eq_one_iff] at q
      obtain ⟨j, hj⟩ := q
      have p : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
      have hj' : ((a.val : ℂ) - b.val) = j * n := by
        have := congrArg (fun z => z * n / (2 * Real.pi * I)) hj
        field_simp at this
        linear_combination this
      have hz : (a.val : ℤ) - b.val = j * n := by exact_mod_cast hj'
      have la : (a.val : ℤ) < n := by exact_mod_cast ZMod.val_lt a
      have lb : (b.val : ℤ) < n := by exact_mod_cast ZMod.val_lt b
      have j0 : j = 0 := by
        have n1 : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
        by_contra q
        rcases lt_or_gt_of_ne q with q | q
        · nlinarith [Int.natCast_nonneg a.val]
        · nlinarith [Int.natCast_nonneg b.val]
      rw [j0, zero_mul] at hz
      exact h (ZMod.val_injective n (by omega))
    have g := geom_sum_mul w n
    rw [w1, sub_self] at g
    rw [s, (mul_eq_zero.1 g).resolve_right (sub_ne_zero.2 w2), mul_zero]

theorem val_succ (a : ZMod n) : (a + 1).val = if a.val + 1 = n then 0 else a.val + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne n)).symm⟩
  have := Fin.val_add_one (n := m) a
  have l : (a = (Fin.last m : Fin (m + 1))) ↔ a.val + 1 = m + 1 := by
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact Fin.ext (show a.val = m by omega)
  refine Eq.trans this ?_
  by_cases h : a.val + 1 = m + 1
  · exact (if_pos (l.2 h)).trans (if_pos h).symm
  · exact (if_neg fun q => h (l.1 q)).trans (if_neg h).symm

/-- Sign at the wrap. -/
noncomputable def sg1 (θ : ℝ) (a : ZMod n) : ℂ := if a.val + 1 = n then Complex.exp (2 * Real.pi * I * θ) else 1

/-- One step on a twisted character. -/
theorem ze_step (θ : ℝ) (k a : ZMod n) : sg1 θ a * ze n θ k ^ (a + 1).val = ze n θ k * ze n θ k ^ a.val := by
  unfold sg1
  rw [val_succ, ← pow_succ']
  split_ifs with h
  · rw [pow_zero, mul_one, h, ze_pow]
  · rw [one_mul]

variable {t : ℕ} [NeZero t]

/-- Phases of the colours. -/
noncomputable def th (c : Fin 3) : Fin 2 → ℝ := ![if c = 0 then 0 else 1 / 2, if c = 1 then 0 else 1 / 2]

/-- Characters on the torus. -/
noncomputable def ch (c : Fin 3) (x p : Tx n t) : ℂ := ze n (th c 0) p.1 ^ x.1.val * ze n (th c 1) p.2.1 ^ x.2.1.val * ze t 0 p.2.2 ^ x.2.2.val

/-- Phases of the steps. -/
noncomputable def zi (c i : Fin 3) (p : Tx n t) : ℂ := (![ze n (th c 0) p.1, ze n (th c 1) p.2.1, ze t 0 p.2.2] : Fin 3 → ℂ) i

theorem half_exp : Complex.exp (2 * Real.pi * I * ((1 / 2 : ℝ) : ℂ)) = -1 := by
  rw [show 2 * Real.pi * I * ((1 / 2 : ℝ) : ℂ) = Real.pi * I by push_cast; ring]; exact Complex.exp_pi_mul_I

theorem ch_step (c i : Fin 3) (x p : Tx n t) : (sc i c x : ℂ) * ch c (x + es i) p = zi c i p * ch c x p := by
  obtain ⟨a, b, z⟩ := x
  have hs : ∀ a : ZMod n, ((sw a : ℝ) : ℂ) = sg1 (1 / 2) a := fun a => by
    unfold sw sg1; rw [half_exp]; split_ifs <;> simp
  have h1 : ∀ {m : ℕ} [NeZero m] (a : ZMod m), sg1 0 a = 1 := fun a => by unfold sg1; simp
  fin_cases i
  · change (sc 0 c (a, b, z) : ℂ) * ch c ((a, b, z) + es 0) p = zi c 0 p * ch c (a, b, z) p
    have e : ((sc 0 c ((a, b, z) : Tx n t) : ℝ) : ℂ) = sg1 (th c 0) a := by
      fin_cases c <;> simp [sc, th, hs, h1]
    rw [es0, e]
    have := ze_step (th c 0) p.1 a
    change sg1 (th c 0) a * (ze n (th c 0) p.1 ^ (a + 1).val * _ * _) = ze n (th c 0) p.1 * (ze n (th c 0) p.1 ^ a.val * _ * _)
    linear_combination (ze n (th c 1) p.2.1 ^ b.val * ze t 0 p.2.2 ^ z.val) * this
  · change (sc 1 c (a, b, z) : ℂ) * ch c ((a, b, z) + es 1) p = zi c 1 p * ch c (a, b, z) p
    have e : ((sc 1 c ((a, b, z) : Tx n t) : ℝ) : ℂ) = sg1 (th c 1) b := by
      fin_cases c <;> simp [sc, th, hs, h1]
    rw [es1, e]
    have := ze_step (th c 1) p.2.1 b
    change sg1 (th c 1) b * (_ * ze n (th c 1) p.2.1 ^ (b + 1).val * _) = ze n (th c 1) p.2.1 * (_ * ze n (th c 1) p.2.1 ^ b.val * _)
    linear_combination (ze n (th c 0) p.1 ^ a.val * ze t 0 p.2.2 ^ z.val) * this
  · change (sc 2 c (a, b, z) : ℂ) * ch c ((a, b, z) + es 2) p = zi c 2 p * ch c (a, b, z) p
    have e : ((sc 2 c ((a, b, z) : Tx n t) : ℝ) : ℂ) = sg1 0 z := by simp [sc, h1]
    rw [es2, e]
    have := ze_step 0 p.2.2 z
    change sg1 0 z * (_ * _ * ze t 0 p.2.2 ^ (z + 1).val) = ze t 0 p.2.2 * (_ * _ * ze t 0 p.2.2 ^ z.val)
    linear_combination (ze n (th c 0) p.1 ^ a.val * ze n (th c 1) p.2.1 ^ b.val) * this

theorem zi_norm (c i : Fin 3) (p : Tx n t) : ‖zi c i p‖ = 1 := by fin_cases i <;> exact ze_norm _ _

/-- Eigenvalues of the Laplacian. -/
noncomputable def mu (c : Fin 3) (p : Tx n t) : ℝ := ∑ i, ‖1 - zi c i p‖ ^ 2

theorem mu_eq (c : Fin 3) (p : Tx n t) : ((mu c p : ℝ) : ℂ) = ∑ i, (2 - zi c i p - (zi c i p)⁻¹) := by
  unfold mu
  push_cast
  refine sum_congr rfl fun i _ => ?_
  have n1 := zi_norm c i p
  have inv : (zi c i p)⁻¹ = (starRingEnd ℂ) (zi c i p) := by rw [Complex.inv_def, Complex.normSq_eq_norm_sq, n1]; simp
  have c1 : zi c i p * (starRingEnd ℂ) (zi c i p) = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, n1]; norm_num
  have := Complex.mul_conj (1 - zi c i p)
  rw [Complex.normSq_eq_norm_sq] at this
  rw [inv]
  push_cast at this
  rw [← this, map_sub, map_one]
  linear_combination c1

theorem lpc_ap (c : Fin 3) (φ : Tx n t → ℝ) (x : Tx n t) : lpc c φ x = ∑ i, (2 * φ x - sc i c (x - es i) * φ (x - es i) - sc i c x * φ (x + es i)) := by
  change ∑ i, (sc i c (x - es i) * (sc i c (x - es i) * φ (x - es i + es i) - φ (x - es i)) - (sc i c x * φ (x + es i) - φ x)) = _
  refine sum_congr rfl fun i _ => ?_
  rw [sub_add_cancel]
  have := sc_sq i c (x - es i)
  linear_combination φ x * this

/-- The complex matrix of the Laplacian. -/
noncomputable def Lm (c : Fin 3) : Matrix (Tx n t) (Tx n t) ℂ := (LinearMap.toMatrix' (lpc (n := n) (t := t) c)).map (algebraMap ℝ ℂ)

theorem Lm_mul (c : Fin 3) (f : Tx n t → ℂ) (x : Tx n t) : ∑ y, Lm c x y * f y = ∑ i, (2 * f x - sc i c (x - es i) * f (x - es i) - sc i c x * f (x + es i)) := by
  have e : ∀ y, Lm c x y = ∑ i, (2 * (if x = y then 1 else 0) - sc i c (x - es i) * (if x - es i = y then 1 else 0) - sc i c x * (if x + es i = y then 1 else 0) : ℂ) := fun y => by
    unfold Lm
    rw [Matrix.map_apply, LinearMap.toMatrix'_apply, lpc_ap]
    simp only [Pi.single_apply, Complex.coe_algebraMap]
    push_cast
    refine sum_congr rfl fun i _ => ?_
    simp only [apply_ite (Complex.ofReal), Complex.ofReal_one, Complex.ofReal_zero]
  simp only [e, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [sub_mul, mul_assoc, ite_mul, one_mul, zero_mul, sum_sub_distrib, ← mul_sum, sum_ite_eq, mem_univ, if_true]

/-- Matrix of characters. -/
noncomputable def Ch (c : Fin 3) : Matrix (Tx n t) (Tx n t) ℂ := Matrix.of fun x p => ch c x p

theorem Lm_Ch (c : Fin 3) : Lm (n := n) (t := t) c * Ch c = Ch c * Matrix.diagonal fun p => ((mu c p : ℝ) : ℂ) := by
  ext x p
  rw [Matrix.mul_apply, Matrix.mul_diagonal]
  change ∑ y, Lm c x y * ch c y p = ch c x p * _
  rw [Lm_mul, mu_eq, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have a := ch_step c i x p
  have b := ch_step c i (x - es i) p
  rw [sub_add_cancel] at b
  have z0 : zi c i p ≠ 0 := fun h => by have := zi_norm c i p; rw [h, norm_zero] at this; norm_num at this
  have s2 : ((sc i c (x - es i) : ℝ) : ℂ) ^ 2 = 1 := by exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) (sc_sq i c (x - es i))
  have b' : (sc i c (x - es i) : ℂ) * ch c (x - es i) p = (zi c i p)⁻¹ * ch c x p := by
    rw [eq_inv_mul_iff_mul_eq₀ z0]
    linear_combination (sc i c (x - es i) : ℂ) * (-b) + ch c x p * s2
  rw [a, b']; ring

theorem Ch_orth (c : Fin 3) : Ch (n := n) (t := t) c * (Ch c).conjTranspose = ((n : ℂ) * n * t) • 1 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
  change ∑ p : Tx n t, ch c x p * (starRingEnd ℂ) (ch c y p) = _
  obtain ⟨a, b, z⟩ := x
  obtain ⟨a', b', z'⟩ := y
  have e : ∀ p : Tx n t, ch c (a, b, z) p * (starRingEnd ℂ) (ch c (a', b', z') p) = (ze n (th c 0) p.1 ^ a.val * (starRingEnd ℂ) (ze n (th c 0) p.1 ^ a'.val)) *
      ((ze n (th c 1) p.2.1 ^ b.val * (starRingEnd ℂ) (ze n (th c 1) p.2.1 ^ b'.val)) * (ze t 0 p.2.2 ^ z.val * (starRingEnd ℂ) (ze t 0 p.2.2 ^ z'.val))) := fun p => by
    unfold ch; rw [map_mul, map_mul]; ring
  simp only [e, Fintype.sum_prod_type, ← mul_sum, ← sum_mul, ze_orth, smul_eq_mul, Prod.mk.injEq]
  by_cases h1 : a = a' <;> by_cases h2 : b = b' <;> by_cases h3 : z = z' <;> simp [h1, h2, h3, mul_assoc]

/-- **Determinant of the Laplacian of one colour.** -/
theorem det_lpc (c : Fin 3) : LinearMap.det (lpc (n := n) (t := t) c) = ∏ p : Tx n t, mu c p := by
  have d0 : (Ch (n := n) (t := t) c).det ≠ 0 := fun h => by
    have := congrArg Matrix.det (Ch_orth (n := n) (t := t) c)
    rw [Matrix.det_mul, h, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one] at this
    have n0 : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
    have t0 : (t : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne t
    exact pow_ne_zero _ (mul_ne_zero (mul_ne_zero n0 n0) t0) this.symm
  have h := congrArg Matrix.det (Lm_Ch (n := n) (t := t) c)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_comm] at h
  have h2 := mul_left_cancel₀ d0 h
  have h3 : (Lm (n := n) (t := t) c).det = ((LinearMap.det (lpc (n := n) (t := t) c) : ℝ) : ℂ) := by
    rw [← LinearMap.det_toMatrix']; unfold Lm
    exact ((algebraMap ℝ ℂ).map_det _).symm
  rw [h3] at h2
  exact_mod_cast h2

end P4.Tor
