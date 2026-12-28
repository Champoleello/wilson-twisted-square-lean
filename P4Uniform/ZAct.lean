import P4Uniform.ZWhite

/-!
# The action in the chart: quadratic form, cubic form and quartic remainder
-/

open Quaternion Finset

namespace P4.Tor

theorem sg_near {p : ℍ[ℝ]} (h : ‖p‖ ≤ 1 / 4) : |sg p - 1| ≤ ‖p‖ ^ 2 := by
  have n0 := norm_nonneg p
  unfold sg
  have a : √(1 - ‖p‖ ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith)
  have b : 1 - ‖p‖ ^ 2 ≤ √(1 - ‖p‖ ^ 2) := Real.le_sqrt_of_sq_le (by
    have y0 : 0 ≤ ‖p‖ ^ 2 := sq_nonneg _
    have y1 : ‖p‖ ^ 2 ≤ 1 := by nlinarith
    nlinarith [mul_nonneg y0 (sub_nonneg.2 y1)])
  rw [abs_le]; constructor <;> linarith

theorem four_sum (a b c d : ℝ) : (a + b + c + d) ^ 4 ≤ 64 * (a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4) := by
  have two : ∀ x y : ℝ, (x + y) ^ 4 ≤ 8 * (x ^ 4 + y ^ 4) := fun x y => by
    nlinarith [sq_nonneg (x - y), sq_nonneg (x ^ 2 - y ^ 2), mul_nonneg (sq_nonneg (x - y)) (sq_nonneg (x + y)), mul_nonneg (sq_nonneg (x - y)) (sq_nonneg (x - y))]
  have h1 := two (a + b) (c + d)
  have h2 := two a b
  have h3 := two c d
  rw [show a + b + c + d = (a + b) + (c + d) by ring]
  linarith

set_option maxHeartbeats 1000000 in
open scoped InnerProductSpace in
/-- One plaquette of the chart. -/
theorem plaq {p p' q q' : ℍ[ℝ]} (rp : p.re = 0) (rp' : p'.re = 0) (rq : q.re = 0) (rq' : q'.re = 0)
    (hp : ‖p‖ ≤ 1 / 4) (hp' : ‖p'‖ ≤ 1 / 4) (hq : ‖q‖ ≤ 1 / 4) (hq' : ‖q'‖ ≤ 1 / 4) :
    |‖qs p * qs p' - qs q * qs q'‖ ^ 2 - ‖(p' - q) - (q' - p)‖ ^ 2 - 2 * ⟪(p' - q) - (q' - p), (p * p' - q * q').im⟫_ℝ|
      ≤ 1152 * (‖p‖ ^ 4 + ‖p'‖ ^ 4 + ‖q‖ ^ 4 + ‖q'‖ ^ 4) := by
  have a1 := sg_near hp; have a2 := sg_near hp'; have a3 := sg_near hq; have a4 := sg_near hq'
  obtain ⟨u1, e1⟩ : ∃ u, u = sg p - 1 := ⟨_, rfl⟩
  obtain ⟨u2, e2⟩ : ∃ u, u = sg p' - 1 := ⟨_, rfl⟩
  obtain ⟨u3, e3⟩ : ∃ u, u = sg q - 1 := ⟨_, rfl⟩
  obtain ⟨u4, e4⟩ : ∃ u, u = sg q' - 1 := ⟨_, rfl⟩
  rw [← e1] at a1; rw [← e2] at a2; rw [← e3] at a3; rw [← e4] at a4
  obtain ⟨w, hw⟩ : ∃ w, w = (p' - q) - (q' - p) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = p * p' - q * q' := ⟨_, rfl⟩
  obtain ⟨E1, hE1⟩ : ∃ E, E = u1 • p' + u2 • p - u3 • q' - u4 • q := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = (u1 + u2 + u1 * u2) - (u3 + u4 + u3 * u4) := ⟨_, rfl⟩
  have X : qs p * qs p' - qs q * qs q' = w + (B + E1 + (r : ℍ[ℝ])) := by
    have f : ∀ v : ℍ[ℝ], ∀ u : ℝ, u = sg v - 1 → qs v = 1 + (u : ℍ[ℝ]) + v := fun v u h => by unfold qs; rw [h]; push_cast; abel
    rw [f p u1 e1, f p' u2 e2, f q u3 e3, f q' u4 e4, hw, hB, hE1, hr]
    simp only [← Quaternion.coe_mul_eq_smul]
    push_cast
    have c1 := Quaternion.coe_commutes u2 p
    have c2 := Quaternion.coe_commutes u4 q
    calc _ = (u1 : ℍ[ℝ]) * p' + p * u2 - (u3 : ℍ[ℝ]) * q' - q * u4 + (p + p' - q - q') + (p * p' - q * q')
          + ((u1 : ℍ[ℝ]) + u2 + u1 * u2 - (u3 + u4 + u3 * u4)) := by noncomm_ring
      _ = _ := by rw [← c1, ← c2]; noncomm_ring
  have wr : w.re = 0 := by rw [hw]; simp [rp, rp', rq, rq']
  have ir : ⟪w, (r : ℍ[ℝ])⟫_ℝ = 0 := by rw [Quaternion.inner_def]; simp [wr]
  have iB : ⟪w, B⟫_ℝ = ⟪w, B.im⟫_ℝ := by
    have : B = (B.re : ℍ[ℝ]) + B.im := (Quaternion.re_add_im B).symm
    conv_lhs => rw [this]
    rw [inner_add_right]
    have : ⟪w, (B.re : ℍ[ℝ])⟫_ℝ = 0 := by rw [Quaternion.inner_def]; simp [wr]
    rw [this, zero_add]
  obtain ⟨s, hs⟩ : ∃ s, s = ‖p‖ + ‖p'‖ + ‖q‖ + ‖q'‖ := ⟨_, rfl⟩
  have n1 := norm_nonneg p; have n2 := norm_nonneg p'; have n3 := norm_nonneg q; have n4 := norm_nonneg q'
  have s0 : 0 ≤ s := by rw [hs]; positivity
  have s1 : s ≤ 1 := by rw [hs]; linarith
  have ps : ‖p‖ ≤ s := by rw [hs]; linarith
  have ps' : ‖p'‖ ≤ s := by rw [hs]; linarith
  have qs1 : ‖q‖ ≤ s := by rw [hs]; linarith
  have qs1' : ‖q'‖ ≤ s := by rw [hs]; linarith
  have sq4 : ‖p‖ ^ 2 + ‖p'‖ ^ 2 + ‖q‖ ^ 2 + ‖q'‖ ^ 2 ≤ s ^ 2 := by
    rw [hs]; nlinarith [mul_nonneg n1 n2, mul_nonneg n1 n3, mul_nonneg n1 n4, mul_nonneg n2 n3, mul_nonneg n2 n4, mul_nonneg n3 n4]
  have bw : ‖w‖ ≤ s := by
    rw [hw, hs]
    calc _ ≤ ‖p' - q‖ + ‖q' - p‖ := norm_sub_le _ _
      _ ≤ (‖p'‖ + ‖q‖) + (‖q'‖ + ‖p‖) := add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
      _ = _ := by ring
  have bB : ‖B‖ ≤ s ^ 2 := by
    rw [hB]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    nlinarith [sq_nonneg (‖p‖ - ‖p'‖), sq_nonneg (‖q‖ - ‖q'‖)]
  have t1 : ‖u1 • p'‖ ≤ ‖p‖ ^ 2 * s := by rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul a1 ps' n2 (sq_nonneg _)
  have t2 : ‖u2 • p‖ ≤ ‖p'‖ ^ 2 * s := by rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul a2 ps n1 (sq_nonneg _)
  have t3 : ‖u3 • q'‖ ≤ ‖q‖ ^ 2 * s := by rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul a3 qs1' n4 (sq_nonneg _)
  have t4 : ‖u4 • q‖ ≤ ‖q'‖ ^ 2 * s := by rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul a4 qs1 n3 (sq_nonneg _)
  have bE : ‖E1‖ ≤ s ^ 3 := by
    rw [hE1]
    have h1 := norm_sub_le (u1 • p' + u2 • p - u3 • q') (u4 • q)
    have h2 := norm_sub_le (u1 • p' + u2 • p) (u3 • q')
    have h3 := norm_add_le (u1 • p') (u2 • p)
    have := mul_le_mul_of_nonneg_right sq4 s0
    have c : s ^ 2 * s = s ^ 3 := by ring
    linarith
  have br : |r| ≤ 2 * s ^ 2 := by
    have m1 : |u1 * u2| ≤ ‖p‖ ^ 2 := by
      rw [abs_mul]
      calc _ ≤ ‖p‖ ^ 2 * 1 := mul_le_mul a1 (a2.trans (by nlinarith)) (abs_nonneg _) (sq_nonneg _)
        _ = _ := mul_one _
    have m2 : |u3 * u4| ≤ ‖q‖ ^ 2 := by
      rw [abs_mul]
      calc _ ≤ ‖q‖ ^ 2 * 1 := mul_le_mul a3 (a4.trans (by nlinarith)) (abs_nonneg _) (sq_nonneg _)
        _ = _ := mul_one _
    rw [abs_le] at a1 a2 a3 a4 m1 m2 ⊢
    rw [hr]
    constructor <;> linarith [sq_nonneg ‖p‖, sq_nonneg ‖p'‖, sq_nonneg ‖q‖, sq_nonneg ‖q'‖, a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, m1.1, m1.2, m2.1, m2.2]
  have s2 : s ^ 2 ≤ 1 := by nlinarith
  have bS : ‖B + E1 + (r : ℍ[ℝ])‖ ≤ 4 * s ^ 2 := by
    have := norm_add₃_le (a := B) (b := E1) (c := (r : ℍ[ℝ]))
    rw [Quaternion.norm_coe, Real.norm_eq_abs] at this
    have : s ^ 3 ≤ s ^ 2 := by nlinarith [sq_nonneg s]
    linarith
  have e : ‖qs p * qs p' - qs q * qs q'‖ ^ 2 - ‖w‖ ^ 2 - 2 * ⟪w, B.im⟫_ℝ = 2 * ⟪w, E1⟫_ℝ + ‖B + E1 + (r : ℍ[ℝ])‖ ^ 2 := by
    rw [X, @norm_add_sq_real, inner_add_right, inner_add_right, ir, iB]; ring
  have iE : |⟪w, E1⟫_ℝ| ≤ s ^ 4 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc _ ≤ s * s ^ 3 := mul_le_mul bw bE (norm_nonneg _) s0
      _ = _ := by ring
  have fS : ‖B + E1 + (r : ℍ[ℝ])‖ ^ 2 ≤ 16 * s ^ 4 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) bS 2).trans (le_of_eq (by ring))
  have s4 : s ^ 4 ≤ 64 * (‖p‖ ^ 4 + ‖p'‖ ^ 4 + ‖q‖ ^ 4 + ‖q'‖ ^ 4) := by rw [hs]; exact four_sum _ _ _ _
  rw [← hw, ← hB, e]
  rw [abs_le] at iE ⊢
  constructor <;> linarith [sq_nonneg ‖B + E1 + (r : ℍ[ℝ])‖, iE.1, iE.2]

variable {n t : ℕ} [NeZero n] [NeZero t]

/-- The linear part of the curvature. -/
noncomputable def cul (a : V1 n t) (i j : Fin 3) (x : Tx n t) : ℍ[ℝ] :=
  (Ts sp i (f1 j a) x - cq a (j, x)) - (Ts sp j (f1 i a) x - cq a (i, x))
/-- The quadratic part of the curvature. -/
noncomputable def bra (a : V1 n t) (i j : Fin 3) (x : Tx n t) : ℍ[ℝ] :=
  (cq a (i, x) * Ts sp i (f1 j a) x - cq a (j, x) * Ts sp j (f1 i a) x).im

open scoped InnerProductSpace in
/-- One term of the cubic form. -/
noncomputable def cu1 (a : V1 n t) (i j : Fin 3) : ℝ := ∑ x, ⟪cul a i j x, bra a i j x⟫_ℝ
/-- The cubic form. -/
noncomputable def Cu (a : V1 n t) : ℝ := cu1 a 0 1 + cu1 a 0 2 + cu1 a 1 2

/-- Action of the configuration with given link coordinates. -/
noncomputable def Sa (a : V1 n t) : ℝ := St fun i x => rb (QQ 1 a) (i, x)

theorem ul_rb (a : V1 n t) (h : ∀ e, ‖cq a e‖ ≤ 1 / 4) (i : Fin 3) (x : Tx n t) :
    ul sp (fun i x => rb (QQ 1 a) (i, x)) i x = qs (cq a (i, x)) := by
  change ((QQ 1 a (i, x) * As sp i x : SU2) : ℍ[ℝ]) * star (Ar sp.1 i x) = _
  rw [Metric.unitSphere.coe_mul, mul_assoc]
  change (QQ 1 a (i, x) : ℍ[ℝ]) * (Ar sp.1 i x * star (Ar sp.1 i x)) = _
  rw [umul_star (Ar_norm sp.2 i x), mul_one, QQ_coe _ _ ((h _).trans (by norm_num))]

theorem sum_T4 (a : V1 n t) (i j : Fin 3) : ∑ x, ‖Ts sp i (f1 j a) x‖ ^ 4 = ∑ x, ‖cq a (j, x)‖ ^ 4 := by
  simp only [Ts_ap, conj_norm (Ar_norm sp.2 _ _), f1_ap]
  exact Equiv.sum_comp (Equiv.addRight (es i)) fun x => ‖cq a (j, x)‖ ^ 4

open scoped InnerProductSpace in
theorem act_pair (a : V1 n t) (h : ∀ e, ‖cq a e‖ ≤ 1 / 4) (i j : Fin 3) :
    |∑ x, ‖Fd (fun i x => rb (QQ 1 a) (i, x)) i j x‖ ^ 2 - ∑ x, ‖cul a i j x‖ ^ 2 - 2 * cu1 a i j|
      ≤ 1152 * (2 * ∑ x, ‖cq a (i, x)‖ ^ 4 + 2 * ∑ x, ‖cq a (j, x)‖ ^ 4) := by
  have T : ∀ i j x, Ts sp i (WithLp.toLp 2 fun x => qs (cq a (j, x))) x = qs (Ts sp i (f1 j a) x) := fun i j x => by
    rw [Ts_ap, Ts_ap, ← qs_conj (Ar_norm sp.2 _ _)]; rfl
  have pt : ∀ x, |‖Fd (fun i x => rb (QQ 1 a) (i, x)) i j x‖ ^ 2 - ‖cul a i j x‖ ^ 2 - 2 * ⟪cul a i j x, bra a i j x⟫_ℝ|
      ≤ 1152 * (‖cq a (i, x)‖ ^ 4 + ‖Ts sp i (f1 j a) x‖ ^ 4 + ‖cq a (j, x)‖ ^ 4 + ‖Ts sp j (f1 i a) x‖ ^ 4) := fun x => by
    have e : ∀ i, ul sp (fun i x => rb (QQ 1 a) (i, x)) i = WithLp.toLp 2 fun x => qs (cq a (i, x)) := fun i => by
      ext1 x; exact ul_rb a h i x
    have nT : ∀ i j x, ‖Ts sp i (f1 j a) x‖ ≤ 1 / 4 := fun i j x => by
      rw [Ts_ap, conj_norm (Ar_norm sp.2 _ _)]; exact h _
    rw [Fd_eq sp, e, e, T, T]
    exact plaq (cq_re _ _) (Ts_re (fun x => cq_re _ _) _ _) (cq_re _ _) (Ts_re (fun x => cq_re _ _) _ _) (h _) (nT _ _ _) (h _) (nT _ _ _)
  unfold cu1
  rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => pt x).trans (le_of_eq ?_))
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_T4, sum_T4]; ring

/-- On transverse fields the curvature carries the whole energy. -/
theorem cul_Kn (a : Wt n t) : ∑ x, ‖cul a.1 0 1 x‖ ^ 2 + ∑ x, ‖cul a.1 0 2 x‖ ^ 2 + ∑ x, ‖cul a.1 1 2 x‖ ^ 2 = Kn (fa a) := by
  have := weitz3 (Ts (n := n) (t := t) sp) (Ts_comm sp) (fa a)
  rw [dv_zero a, norm_zero] at this
  simp only [PiLp.norm_sq_eq_of_L2] at this
  unfold Kn
  simp only [PiLp.norm_sq_eq_of_L2]
  rw [← this]; unfold cul
  simp only [PiLp.sub_apply]
  norm_num
  rfl

/-- **Expansion of the action.** -/
theorem act_exp (a : Wt n t) (h : ∀ e, ‖cq a.1 e‖ ≤ 1 / 4) : |Sa a.1 - Kn (fa a) / 2 - Cu a.1| ≤ 2304 * ∑ e, ‖cq a.1 e‖ ^ 4 := by
  have a1 := act_pair a.1 h 0 1; have a2 := act_pair a.1 h 0 2; have a3 := act_pair a.1 h 1 2
  have k := cul_Kn a
  rw [Fintype.sum_prod_type (f := fun e : Lk n t => ‖cq a.1 e‖ ^ 4), Fin.sum_univ_three]
  unfold Sa St Cu
  rw [abs_le] at *
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

end P4.Tor
