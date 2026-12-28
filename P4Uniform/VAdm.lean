import P4Uniform.VPoin
import P4Uniform.UChart

/-!
# Admissible transverse fields

Transverse fields with small Dirichlet energy, `L² K ≤ 1/240`, act as small multiplication operators relative to the
covariant differences. So the exact gauge fixing applies to them.
-/

open Quaternion Finset

namespace P4.Tor
variable {n t : ℕ} [NeZero n] [NeZero t]

/-- Dirichlet energy of a link field. -/
noncomputable def Kn (a : Fin 3 → Fld n t) : ℝ := ∑ i, ∑ j, ‖Ts sp i (a j) - a j‖ ^ 2

/-- Poincaré for imaginary fields, from the twist. -/
theorem tw_poin (f : Fld n t) (h : ∀ x, (f x).re = 0) : ‖f‖ ^ 2 ≤ (n : ℝ) ^ 2 * (‖Ts sp 0 f - f‖ ^ 2 + ‖Ts sp 1 f - f‖ ^ 2) := by
  have h1 : ∑ x : Tx n t, (f x).imI ^ 2 ≤ (n : ℝ) ^ 2 * ∑ x : Tx n t, (sw x.2.1 * (f (x + es 1)).imI - (f x).imI) ^ 2 := by
    simp only [Fintype.sum_prod_type, es1]
    rw [mul_sum]; refine sum_le_sum fun a _ => ?_
    rw [sum_comm, sum_comm (f := fun b c => (sw b * (f (a, b + 1, c)).imI - (f (a, b, c)).imI) ^ 2), mul_sum]
    exact sum_le_sum fun c _ => anti_poin fun u => (f (a, u, c)).imI
  have h2 : ∀ w : ℍ[ℝ] → ℝ, ∑ x : Tx n t, w (f x) ^ 2 ≤ (n : ℝ) ^ 2 * ∑ x : Tx n t, (sw x.1 * w (f (x + es 0)) - w (f x)) ^ 2 := fun w => by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, sum_comm,
      sum_comm (f := fun a (y : ZMod n × ZMod t) => (sw a * w (f ((a, y) + es 0)) - w (f (a, y))) ^ 2), mul_sum]
    refine sum_le_sum fun y _ => ?_
    have := anti_poin fun u => w (f (u, y))
    refine this.trans (le_of_eq ?_)
    congr 1
    refine sum_congr rfl fun a _ => ?_
    rw [show ((a, y) : Tx n t) + es 0 = (a + 1, y) from es0 a y.1 y.2]
  have hJ := h2 fun q => q.imJ
  have hK := h2 fun q => q.imK
  have a0 : ∀ x : Tx n t, (sw x.1 * (f (x + es 0)).imJ - (f x).imJ) ^ 2 + (sw x.1 * (f (x + es 0)).imK - (f x).imK) ^ 2
      ≤ ‖(Ts sp 0 f - f) x‖ ^ 2 := fun x => by
    obtain ⟨a, b, z⟩ := x
    rw [PiLp.sub_apply, T0_ap, nsq, es0]; simp
    nlinarith [sq_nonneg ((f (a + 1, b, z)).re - (f (a, b, z)).re), sq_nonneg ((f (a + 1, b, z)).imI - (f (a, b, z)).imI)]
  have a1 : ∀ x : Tx n t, (sw x.2.1 * (f (x + es 1)).imI - (f x).imI) ^ 2 ≤ ‖(Ts sp 1 f - f) x‖ ^ 2 := fun x => by
    obtain ⟨a, b, z⟩ := x
    rw [PiLp.sub_apply, T1_ap, nsq, es1]; simp
    nlinarith [sq_nonneg ((f (a, b + 1, z)).re - (f (a, b, z)).re), sq_nonneg ((f (a, b + 1, z)).imJ - (f (a, b, z)).imJ),
      sq_nonneg (sw b * (f (a, b + 1, z)).imK - (f (a, b, z)).imK)]
  have s0 := sum_le_sum fun x (_ : x ∈ (univ : Finset (Tx n t))) => a0 x
  have s1 := sum_le_sum fun x (_ : x ∈ (univ : Finset (Tx n t))) => a1 x
  rw [sum_add_distrib, ← nrm2] at s0
  rw [← nrm2] at s1
  have e : ‖f‖ ^ 2 = ∑ x, (f x).imI ^ 2 + ∑ x, (f x).imJ ^ 2 + ∑ x, (f x).imK ^ 2 := by
    rw [nrm2, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by rw [nsq, h]; ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add s0 s1) (sq_nonneg (n : ℝ))]

/-- Fourth power of imaginary fields. -/
theorem im4 (f : Fld n t) (h : ∀ x, (f x).re = 0) :
    ∑ x, ‖f x‖ ^ 4 ≤ 6 * (n : ℝ) ^ 2 * (‖Ts sp 0 f - f‖ ^ 2 + ‖Ts sp 1 f - f‖ ^ 2) ^ 2 := by
  refine (tfour_le sp f h).trans ?_
  have := tw_poin f h
  have p : 0 ≤ ‖Ts sp 0 f - f‖ ^ 2 + ‖Ts sp 1 f - f‖ ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right this p]

/-- Real part of the signed difference. -/
theorem Dz_re (r : ℝ) (i : Fin 3) (κ : Fld n t) (x : Tx n t) : (Dz sp r i κ x).re = zz r i x * (κ (x + es i)).re - (κ x).re := by
  have a : (Ts sp i κ x).re = (κ (x + es i)).re := by
    rw [Ts_ap]
    have h := umul_star (Ar_norm sp.2 i x)
    obtain ⟨A, hA⟩ : ∃ A, A = Ar sp.1 i x := ⟨_, rfl⟩
    rw [← hA] at h ⊢
    have := congrArg QuaternionAlgebra.re h
    simp at this
    simp; linear_combination (κ (x + es i)).re * this
  unfold Dz
  have b : ∀ (z : ℝ) (q : ℍ[ℝ]), ((z : ℍ[ℝ]) * q).re = z * q.re := fun z q => by simp
  rw [Quaternion.re_sub, b, a]

/-- Imaginary part field. -/
noncomputable def imf (κ : Fld n t) : Fld n t := WithLp.toLp 2 fun x => (κ x).im

theorem Dz_im (r : ℝ) (i : Fin 3) (hi : i ≠ 2) (κ : Fld n t) (x : Tx n t) : (Dz sp r i κ x).im = (Ts sp i (imf κ) - imf κ) x := by
  have z : zz r i x = 1 := by unfold zz; rw [if_neg fun q => hi q.1]
  unfold Dz
  rw [z, Quaternion.coe_one, one_mul, PiLp.sub_apply, Ts_ap, Ts_ap]
  change _ = Ar sp.1 i x * (κ (x + es i)).im * star (Ar sp.1 i x) - (κ x).im
  rw [← Ts_im]; ext <;> simp

set_option maxHeartbeats 600000 in
/-- Fourth power of a gauge parameter with either sign. -/
theorem kap4 {r : ℝ} (hr : r = 1 ∨ r = -1) (κ : Fld n t) (h0 : r = 1 → ∑ x, (κ x).re = 0) {L : ℝ} (hn : (n : ℝ) ≤ L) (ht : (t : ℝ) ≤ L) :
    ∑ x, ‖κ x‖ ^ 4 ≤ 33 * L ^ 4 / (n : ℝ) ^ 2 * (∑ i, ∑ x, ‖Dz sp r i κ x‖ ^ 2) ^ 2 := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have t0 : (0 : ℝ) < t := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne t)
  obtain ⟨E, hE⟩ : ∃ E, E = ∑ i, ∑ x, ‖Dz sp r i κ x‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : Tx n t → ℝ, f = fun x => (κ x).re := ⟨_, rfl⟩
  obtain ⟨E2, hE2⟩ : ∃ E2, E2 = ∑ x : Tx n t, (zz r 2 x * f (x + es 2) - f x) ^ 2 := ⟨_, rfl⟩
  have split : ∀ i, ∑ x, ‖Dz sp r i κ x‖ ^ 2 = ∑ x : Tx n t, (zz r i x * f (x + es i) - f x) ^ 2 + ∑ x, ‖(Dz sp r i κ x).im‖ ^ 2 := fun i => by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => by rw [norm_sq_im, Dz_re, hf]
  have z1 : ∀ i, i ≠ 2 → ∀ x : Tx n t, zz r i x = 1 := fun i hi x => by unfold zz; rw [if_neg fun q => hi q.1]
  have im0 : ∀ i, i ≠ 2 → ∑ x, ‖(Dz sp r i κ x).im‖ ^ 2 = ‖Ts sp i (imf κ) - imf κ‖ ^ 2 := fun i hi => by
    rw [nrm2]; exact sum_congr rfl fun x _ => by rw [Dz_im r i hi]
  have tot : E0 f + E1 f + E2 + (‖Ts sp 0 (imf κ) - imf κ‖ ^ 2 + ‖Ts sp 1 (imf κ) - imf κ‖ ^ 2) ≤ E := by
    rw [hE, Fin.sum_univ_three, split 0, split 1, split 2, im0 0 (by decide), im0 1 (by decide), ← hE2]
    simp only [z1 0 (by decide), z1 1 (by decide), one_mul]
    have : 0 ≤ ∑ x, ‖(Dz sp r 2 κ x).im‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    unfold E0 E1; linarith
  obtain ⟨G, hG⟩ : ∃ G, G = ‖Ts sp 0 (imf κ) - imf κ‖ ^ 2 + ‖Ts sp 1 (imf κ) - imf κ‖ ^ 2 := ⟨_, rfl⟩
  have G0 : 0 ≤ G := by rw [hG]; positivity
  have e0 := E0_nonneg f
  have e1 := E1_nonneg f
  have e2 : 0 ≤ E2 := hE2 ▸ sum_nonneg fun _ _ => sq_nonneg _
  rw [← hG] at tot
  have I := im4 (imf κ) fun x => by change ((κ x).im).re = 0; simp
  rw [← hG] at I
  have n2 : (n : ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ n0.le hn 2
  have t2 : (t : ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ t0.le ht 2
  have X : ∑ x, f x ^ 2 ≤ 3 / 2 * L ^ 2 * (E0 f + E1 f + E2) := by
    rcases hr with rfl | rfl
    · have := mean_poin (f := f) (by rw [hf]; exact h0 rfl) hn ht
      rw [hE2]; simpa only [zz_one, one_mul] using this
    · have := last_poin f
      have k : ∀ x : Tx n t, zz (-1) 2 x = sw x.2.2 := fun x => by unfold zz sw; simp
      simp only [← k] at this
      rw [← hE2] at this
      nlinarith [mul_le_mul_of_nonneg_right t2 e2, mul_nonneg (sq_nonneg L) e0, mul_nonneg (sq_nonneg L) e1, mul_nonneg (sq_nonneg L) e2]
  obtain ⟨X0, hX0⟩ : ∃ X0, X0 = ∑ x, f x ^ 2 := ⟨_, rfl⟩
  have x0 : 0 ≤ X0 := hX0 ▸ sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨R, hR⟩ : ∃ R, R = E0 f + E1 f + E2 := ⟨_, rfl⟩
  have R0 : 0 ≤ R := by rw [hR]; linarith
  have S := scal4 f
  rw [← hX0] at S X
  rw [← hR] at X tot
  obtain ⟨M, hM⟩ : ∃ M, M = L ^ 4 / (n : ℝ) ^ 2 := ⟨_, rfl⟩
  have M1 : L ^ 2 ≤ M := by
    rw [hM, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left n2 (sq_nonneg L)]
  have S1 : 2 * X0 ^ 2 / (n : ℝ) ^ 2 ≤ 9 / 2 * M * R ^ 2 := by
    rw [hM, div_le_iff₀ (by positivity)]
    have := pow_le_pow_left₀ x0 X 2
    have q : 9 / 2 * (L ^ 4 / (n : ℝ) ^ 2) * R ^ 2 * (n : ℝ) ^ 2 = 9 / 2 * L ^ 4 * R ^ 2 := by field_simp
    rw [q]; nlinarith
  have S2 : 4 * X0 * (E0 f + E1 f) ≤ 6 * M * R ^ 2 := by
    have a : X0 * (E0 f + E1 f) ≤ (3 / 2 * L ^ 2 * R) * R := mul_le_mul X (by rw [hR]; linarith) (by linarith) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right M1 (sq_nonneg R)]
  have F : ∑ x, ‖κ x‖ ^ 4 ≤ 2 * ∑ x, f x ^ 4 + 2 * ∑ x, ‖imf κ x‖ ^ 4 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    have := norm_sq_im (κ x)
    rw [show ‖κ x‖ ^ 4 = (‖κ x‖ ^ 2) ^ 2 by ring, this, hf]
    change _ ≤ 2 * (κ x).re ^ 4 + 2 * ‖(κ x).im‖ ^ 4
    nlinarith [sq_nonneg ((κ x).re ^ 2 - ‖(κ x).im‖ ^ 2)]
  rw [← hE, show 33 * L ^ 4 / (n : ℝ) ^ 2 = 33 * M by rw [hM]; ring]
  have M0 : 0 ≤ M := (sq_nonneg L).trans M1
  have t3 : (R + G) ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ (by linarith) tot 2
  have g1 := mul_le_mul_of_nonneg_right (n2.trans M1) (sq_nonneg G)
  have g2 : M * R ^ 2 ≤ M * (R + G) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ R0 (by linarith) 2) M0
  have g3 : M * G ^ 2 ≤ M * (R + G) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ G0 (by linarith) 2) M0
  have fin : ∑ x, ‖κ x‖ ^ 4 ≤ 33 * M * (R + G) ^ 2 := by linarith
  exact fin.trans (mul_le_mul_of_nonneg_left t3 (by positivity))

/-- **Small energy gives a small multiplication operator.** -/
theorem okr_of {a : Fin 3 → Fld n t} (ha : ∀ i x, (a i x).re = 0) {L : ℝ} (hn : (n : ℝ) ≤ L) (ht : (t : ℝ) ≤ L)
    (hK : L ^ 2 * Kn a ≤ 1 / 240) {r : ℝ} (hr : r = 1 ∨ r = -1) : Okr sp a r := by
  intro κ h0
  have n0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨E, hE⟩ : ∃ E, E = ∑ i, ∑ x, ‖Dz sp r i κ x‖ ^ 2 := ⟨_, rfl⟩
  have e0 : 0 ≤ E := hE ▸ sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have k := kap4 hr κ h0 hn ht
  rw [← hE] at k ⊢
  obtain ⟨b, hb⟩ : ∃ b : Fin 3 → ℝ, b = fun i => ∑ j, ‖Ts sp j (a i) - a i‖ ^ 2 := ⟨_, rfl⟩
  have b0 : ∀ i, 0 ≤ b i := fun i => hb ▸ sum_nonneg fun _ _ => sq_nonneg _
  have sb : ∑ i, b i = Kn a := by rw [hb]; unfold Kn; exact sum_comm
  have one : ∀ i, ∑ x, ‖a i x‖ ^ 2 * ‖κ x‖ ^ 2 ≤ 15 * L ^ 2 * b i * E := fun i => by
    have c := sum_mul_sq_le_sq_mul_sq univ (fun x => ‖a i x‖ ^ 2) fun x => ‖κ x‖ ^ 2
    simp only [← pow_mul] at c
    have A : ∑ x, ‖a i x‖ ^ (2 * 2) ≤ 6 * (n : ℝ) ^ 2 * b i ^ 2 := by
      refine (im4 (a i) (ha i)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 2) (by positivity))
      rw [hb]; dsimp only; rw [Fin.sum_univ_three]; linarith [sq_nonneg ‖Ts sp 2 (a i) - a i‖]
    refine (le_abs_self _).trans (abs_le_of_sq_le_sq (c.trans ((mul_le_mul A k (sum_nonneg fun _ _ => by positivity) (by positivity)).trans ?_)) (by have := b0 i; positivity))
    have : 6 * (n : ℝ) ^ 2 * b i ^ 2 * (33 * L ^ 4 / (n : ℝ) ^ 2 * E ^ 2) = 198 * (L ^ 2 * b i * E) ^ 2 := by field_simp; ring
    rw [this]; nlinarith [sq_nonneg (L ^ 2 * b i * E)]
  calc _ ≤ ∑ i, 15 * L ^ 2 * b i * E := sum_le_sum fun i _ => one i
    _ = 15 * (L ^ 2 * Kn a) * E := by rw [← sum_mul, ← mul_sum, sb]; ring
    _ ≤ _ := by nlinarith

end P4.Tor
