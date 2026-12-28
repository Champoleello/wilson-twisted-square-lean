import P4Uniform.TFour

/-!
# Curvature on the twisted torus and the a priori bound

In a transverse gauge close to the reference in `ℓ²`, all differences are bounded by the action,
`∑ ‖D i v j‖² ≤ 8 S`.
-/

open Quaternion Finset

namespace P4
variable {n t : ℕ}

abbrev SU := Metric.sphere (0 : ℍ[ℝ]) 1

theorem su_norm (x : SU) : ‖(x : ℍ[ℝ])‖ = 1 := norm_eq_of_mem_sphere x

/-- Defect of one plaquette with its twist. -/
noncomputable def Fd (U : Fin 3 → Tx n t → SU) (i j : Fin 3) (x : Tx n t) : ℍ[ℝ] :=
  U i x * U j (x + es i) - (eta i j x : ℍ[ℝ]) * (U j x * U i (x + es j))

variable [NeZero n] [NeZero t]

/-- Wilson action with twist, without the factor `β`. -/
noncomputable def St (U : Fin 3 → Tx n t → SU) : ℝ :=
  (∑ x, ‖Fd U 0 1 x‖ ^ 2 + ∑ x, ‖Fd U 0 2 x‖ ^ 2 + ∑ x, ‖Fd U 1 2 x‖ ^ 2) / 2

omit [NeZero n] [NeZero t] in
/-- The summand is the usual one, `1 - η Re U_p`. -/
theorem Fd_wilson (U : Fin 3 → Tx n t → SU) (i j : Fin 3) (x : Tx n t) : ‖Fd U i j x‖ ^ 2 / 2
    = 1 - eta i j x * ((U i x : ℍ[ℝ]) * U j (x + es i) * star (U i (x + es j) : ℍ[ℝ]) * star (U j x : ℍ[ℝ])).re := by
  have e : ∀ (a b : ℍ[ℝ]) (r : ℝ), ‖a‖ = 1 → ‖b‖ = 1 → (r = 1 ∨ r = -1) → ‖a - (r : ℍ[ℝ]) * b‖ ^ 2 / 2 = 1 - r * (a * star b).re := by
    intro a b r ha hb hr
    have na := nsq a
    have nb := nsq b
    rw [ha] at na; rw [hb] at nb
    rw [nsq]
    rcases hr with h | h <;> rw [h] <;> simp <;> linarith
  have := e (U i x * U j (x + es i)) (U j x * U i (x + es j)) (eta i j x) (by rw [norm_mul, su_norm, su_norm, one_mul])
    (by rw [norm_mul, su_norm, su_norm, one_mul]) (eta_sq i j x)
  unfold Fd
  rw [this, star_mul, ← mul_assoc]

/-- Links relative to the reference. -/
noncomputable def ul (s : TSg) (U : Fin 3 → Tx n t → SU) (i : Fin 3) : Fld n t := WithLp.toLp 2 fun x => U i x * star (Ar s.1 i x)

/-- Their imaginary part. -/
noncomputable def vl (s : TSg) (U : Fin 3 → Tx n t → SU) (i : Fin 3) : Fld n t := WithLp.toLp 2 fun x => (ul s U i x).im

/-- Distance from the reference. -/
noncomputable def Ds (s : TSg) (U : Fin 3 → Tx n t → SU) : ℝ := ∑ i, ∑ x, ‖ul s U i x - 1‖ ^ 2

theorem ul_norm (s : TSg) (U : Fin 3 → Tx n t → SU) (i : Fin 3) (x : Tx n t) : ‖ul s U i x‖ = 1 := by
  change ‖(U i x : ℍ[ℝ]) * star (Ar s.1 i x)‖ = 1
  rw [norm_mul, su_norm, norm_star, Ar_norm s.2, one_mul]

theorem im_nsq (q : ℍ[ℝ]) : ‖q.im‖ ^ 2 = q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by rw [nsq]; simp

theorem im_norm (q : ℍ[ℝ]) : ‖q.im‖ ^ 2 ≤ ‖q‖ ^ 2 := by rw [im_nsq, nsq]; nlinarith [sq_nonneg q.re]

/-- Close to one, the imaginary part controls the distance. -/
theorem near_im {u : ℍ[ℝ]} (hu : ‖u‖ = 1) (h : ‖u - 1‖ ^ 2 ≤ 1) : 1 / 2 ≤ u.re ∧ ‖u - 1‖ ^ 2 ≤ 2 * ‖u.im‖ ^ 2 := by
  have a := nsq u
  have b := nsq (u - 1)
  rw [hu] at a
  simp at b
  have r : 1 / 2 ≤ u.re := by nlinarith
  exact ⟨r, by rw [im_nsq, b]; nlinarith⟩

theorem Ts_im (s : TSg) (i : Fin 3) (q : ℍ[ℝ]) (x : Tx n t) :
    (Ar s.1 i x * q * star (Ar s.1 i x)).im = Ar s.1 i x * q.im * star (Ar s.1 i x) := by
  have h := umul_star (Ar_norm s.2 i x)
  obtain ⟨a, ha⟩ : ∃ a, a = Ar s.1 i x := ⟨_, rfl⟩
  rw [← ha] at h ⊢
  have n := nsq a
  have na : ‖a‖ = 1 := ha ▸ Ar_norm s.2 i x
  rw [na] at n
  have e : a * q * star a = (q.re : ℍ[ℝ]) + a * q.im * star a := by
    conv_lhs => rw [← Quaternion.re_add_im q]
    rw [mul_add, add_mul, ← Quaternion.coe_commutes, mul_assoc, h, mul_one]
  have r : (a * q.im * star a).re = 0 := by simp; ring
  rw [e]
  ext
  · simp only [Quaternion.re_im]; exact r.symm
  all_goals simp

/-- The defect in terms of the covariant shifts. -/
theorem Fd_eq (s : TSg) (U : Fin 3 → Tx n t → SU) (i j : Fin 3) (x : Tx n t) :
    ‖Fd U i j x‖ = ‖ul s U i x * Ts s i (ul s U j) x - ul s U j x * Ts s j (ul s U i) x‖ := by
  have f := Ar_flat s.1 i j x
  have k : ∀ (k : Fin 3) (y : Tx n t), (U k y : ℍ[ℝ]) = ul s U k y * Ar s.1 k y := fun k y => by
    change _ = (U k y : ℍ[ℝ]) * star (Ar s.1 k y) * Ar s.1 k y
    rw [mul_assoc, ustar_mul (Ar_norm s.2 k y), mul_one]
  have B : ‖Ar s.1 i x * Ar s.1 j (x + es i)‖ = 1 := by rw [norm_mul, Ar_norm s.2, Ar_norm s.2, one_mul]
  have p : ∀ (i j : Fin 3), (U i x : ℍ[ℝ]) * U j (x + es i) = ul s U i x * Ts s i (ul s U j) x * (Ar s.1 i x * Ar s.1 j (x + es i)) := fun i j => by
    rw [k i x, k j (x + es i), Ts_ap]
    calc _ = ul s U i x * Ar s.1 i x * ul s U j (x + es i) * 1 * Ar s.1 j (x + es i) := by noncomm_ring
      _ = _ := by rw [← ustar_mul (Ar_norm s.2 i x)]; noncomm_ring
  have : Fd U i j x = (ul s U i x * Ts s i (ul s U j) x - ul s U j x * Ts s j (ul s U i) x) * (Ar s.1 i x * Ar s.1 j (x + es i)) := by
    unfold Fd
    rw [p i j, p j i, sub_mul]
    congr 1
    rw [f]
    rcases eta_sq i j x with q | q <;> rw [q] <;> simp
  rw [this, norm_mul, B, mul_one]

/-- One plaquette: linear part against defect and quadratic part. -/
theorem lin_quad (a b c d : ℍ[ℝ]) : ‖(d.im - a.im) - (c.im - b.im)‖ ^ 2
    ≤ 2 * ‖b * d - a * c‖ ^ 2 + 2 * (‖b - 1‖ ^ 4 + ‖d - 1‖ ^ 4 + ‖a - 1‖ ^ 4 + ‖c - 1‖ ^ 4) := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (b - 1) * (d - 1) - (a - 1) * (c - 1) := ⟨_, rfl⟩
  have e : (d.im - a.im) - (c.im - b.im) = ((b * d - a * c) - Q).im := by
    have : (b * d - a * c) - Q = (d - a) - (c - b) := by rw [hQ]; noncomm_ring
    rw [this]; ext <;> simp
  have q : ‖Q‖ ≤ ‖b - 1‖ * ‖d - 1‖ + ‖a - 1‖ * ‖c - 1‖ := by
    rw [hQ]; exact (norm_sub_le _ _).trans (by rw [norm_mul, norm_mul])
  have q2 : ‖Q‖ ^ 2 ≤ ‖b - 1‖ ^ 4 + ‖d - 1‖ ^ 4 + ‖a - 1‖ ^ 4 + ‖c - 1‖ ^ 4 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) q 2).trans ?_
    nlinarith [sq_nonneg (‖b - 1‖ * ‖d - 1‖ - ‖a - 1‖ * ‖c - 1‖), sq_nonneg (‖b - 1‖ ^ 2 - ‖d - 1‖ ^ 2), sq_nonneg (‖a - 1‖ ^ 2 - ‖c - 1‖ ^ 2)]
  rw [e]
  refine (im_norm _).trans ((pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_)
  nlinarith [sq_nonneg (‖b * d - a * c‖ - ‖Q‖)]

theorem Ts_sub_one (s : TSg) (i : Fin 3) (f : Fld n t) (x : Tx n t) : ‖Ts s i f x - 1‖ = ‖f (x + es i) - 1‖ := by
  rw [Ts_ap, ← conj_norm (Ar_norm s.2 i x) (f (x + es i) - 1), mul_sub, sub_mul, mul_one, umul_star (Ar_norm s.2 i x)]

theorem pair_bound (s : TSg) (U : Fin 3 → Tx n t → SU) (i j : Fin 3) :
    ‖(Ts s i (vl s U j) - vl s U j) - (Ts s j (vl s U i) - vl s U i)‖ ^ 2
      ≤ 2 * ∑ x, ‖Fd U i j x‖ ^ 2 + 4 * (∑ x, ‖ul s U i x - 1‖ ^ 4 + ∑ x, ‖ul s U j x - 1‖ ^ 4) := by
  rw [nrm2]
  have h1 : ∑ x, ‖Ts s i (ul s U j) x - 1‖ ^ 4 = ∑ x, ‖ul s U j x - 1‖ ^ 4 := by
    simp only [Ts_sub_one]; exact Equiv.sum_comp (Equiv.addRight (es i)) fun x => ‖ul s U j x - 1‖ ^ 4
  have h2 : ∑ x, ‖Ts s j (ul s U i) x - 1‖ ^ 4 = ∑ x, ‖ul s U i x - 1‖ ^ 4 := by
    simp only [Ts_sub_one]; exact Equiv.sum_comp (Equiv.addRight (es j)) fun x => ‖ul s U i x - 1‖ ^ 4
  calc _ ≤ ∑ x, (2 * ‖Fd U i j x‖ ^ 2 + 2 * (‖ul s U i x - 1‖ ^ 4 + ‖Ts s i (ul s U j) x - 1‖ ^ 4 + ‖ul s U j x - 1‖ ^ 4
          + ‖Ts s j (ul s U i) x - 1‖ ^ 4)) := sum_le_sum fun x _ => by
        rw [Fd_eq s]
        have := lin_quad (ul s U j x) (ul s U i x) (Ts s j (ul s U i) x) (Ts s i (ul s U j) x)
        have e : ∀ i j, Ts s i (vl s U j) x = (Ts s i (ul s U j) x).im := fun i j => by
          rw [Ts_ap, Ts_ap, Ts_im]; rfl
        simp only [PiLp.sub_apply, e]
        exact this
    _ = _ := by
        simp only [sum_add_distrib, ← mul_sum]
        rw [h1, h2]; ring

/-- **A priori bound** in a transverse gauge close to the reference. -/
theorem apriori (s : TSg) (U : Fin 3 → Tx n t → SU) (hD : Ds s U ≤ 1 / 400)
    (hv : ∑ i, ((Ts s i).symm (vl s U i) - vl s U i) = 0) :
    ∑ i, ∑ j, ‖Ts s i (vl s U j) - vl s U j‖ ^ 2 ≤ 8 * St U := by
  have pt : ∀ i x, ‖ul s U i x - 1‖ ^ 2 ≤ 1 := fun i x => by
    have a := single_le_sum (f := fun x => ‖ul s U i x - 1‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ x)
    have b := single_le_sum (f := fun i => ∑ x, ‖ul s U i x - 1‖ ^ 2) (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i)
    unfold Ds at hD
    dsimp only at a b; linarith
  have four : ∀ i, ∑ x, ‖ul s U i x - 1‖ ^ 4 ≤ 4 * ∑ x, ‖vl s U i x‖ ^ 4 := fun i => by
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    have := (near_im (ul_norm s U i x) (pt i x)).2
    change _ ≤ 4 * ‖(ul s U i x).im‖ ^ 4
    have p := pow_le_pow_left₀ (sq_nonneg _) this 2
    nlinarith
  have vv : ∀ i, ‖vl s U i‖ ^ 2 ≤ 1 / 400 := fun i => by
    have b := single_le_sum (f := fun i => ∑ x, ‖ul s U i x - 1‖ ^ 2) (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i)
    refine le_trans ?_ (b.trans hD)
    rw [nrm2]
    refine sum_le_sum fun x _ => ?_
    have : vl s U i x = (ul s U i x - 1).im := by change (ul s U i x).im = _; ext <;> simp
    rw [this]; exact im_norm _
  have L : ∀ i, ∑ x, ‖vl s U i x‖ ^ 4 ≤ 6 / 400 * ∑ j, ‖Ts s j (vl s U i) - vl s U i‖ ^ 2 := fun i => by
    refine (tfour_le s (vl s U i) fun x => by change ((ul s U i x).im).re = 0; simp).trans ?_
    rw [Fin.sum_univ_three]
    have := vv i
    have a : 0 ≤ ‖Ts s 0 (vl s U i) - vl s U i‖ ^ 2 + ‖Ts s 1 (vl s U i) - vl s U i‖ ^ 2 := by positivity
    nlinarith [sq_nonneg ‖Ts s 2 (vl s U i) - vl s U i‖]
  have W := weitz3 (Ts s) (fun i j f => Ts_comm s i j f) (vl s U)
  rw [hv, norm_zero] at W
  have p01 := pair_bound s U 0 1
  have p02 := pair_bound s U 0 2
  have p12 := pair_bound s U 1 2
  have f0 := four 0
  have f1 := four 1
  have f2 := four 2
  have l0 := L 0
  have l1 := L 1
  have l2 := L 2
  have c : ∑ i, ∑ j, ‖Ts s i (vl s U j) - vl s U j‖ ^ 2 = ∑ i, ∑ j, ‖Ts s j (vl s U i) - vl s U i‖ ^ 2 := sum_comm
  have c3 : ∑ i, ∑ j, ‖Ts s j (vl s U i) - vl s U i‖ ^ 2 = ∑ j, ‖Ts s j (vl s U 0) - vl s U 0‖ ^ 2
    + ∑ j, ‖Ts s j (vl s U 1) - vl s U 1‖ ^ 2 + ∑ j, ‖Ts s j (vl s U 2) - vl s U 2‖ ^ 2 := Fin.sum_univ_three _
  have K0 : 0 ≤ ∑ i, ∑ j, ‖Ts s i (vl s U j) - vl s U j‖ ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  unfold St
  linarith

end P4
