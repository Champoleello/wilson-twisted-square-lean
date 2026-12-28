import P4Uniform.ZCub
import P4Uniform.UEnd
import P4Uniform.ChDet

/-!
# The Jacobian factor of the chart is `exp (O (∑ |a|²))`
-/

open Quaternion Finset

namespace P4.Tor
variable {n t : ℕ} [NeZero n] [NeZero t]

/-- Gauge part of a link field, one colour. -/
noncomputable def tc (c : Fin 3) (ζ : V1 n t) (x : Tx n t) : ℝ := (Lam.symm ζ).1 (x, c)

theorem tau_co (ζ : V1 n t) (x : Tx n t) (c : Fin 3) : co c (cq (Lam.symm ζ).1 x) = tc c ζ x := by
  unfold cq; rw [co_iq]; rfl

theorem ztau (ζ : V1 n t) (e : Lk n t) (c : Fin 3) : ζ (e, c) = (Lam.symm ζ).2.1 (e, c) - grc c (tc c ζ) e := by
  have k : Lam (Lam.symm ζ) = ζ := Lam.apply_symm_apply ζ
  conv_lhs => rw [← k, Lam_ap]
  change _ - (grL (Lam.symm ζ).1) (e, c) = _
  congr 1
  have h : (grL (Lam.symm ζ).1) (e, c) = co c (cq (grL (Lam.symm ζ).1) e) := by unfold cq; rw [co_iq]
  rw [h, cq_grL, co_sub, co_Ts]
  change sc e.1 c e.2 * co c (cq (Lam.symm ζ).1 (e.2 + es e.1)) - co c (cq (Lam.symm ζ).1 e.2) = _
  rw [tau_co, tau_co]; rfl

/-- The gauge part is controlled colour by colour. -/
theorem Ec_tc (c : Fin 3) (ζ : V1 n t) : Ec c (tc c ζ) ≤ ∑ e, ζ (e, c) ^ 2 := by
  have o : ∑ e, grc c (tc c ζ) e * (Lam.symm ζ).2.1 (e, c) = 0 := by
    rw [← adj_c c (tc c ζ) fun e => (Lam.symm ζ).2.1 (e, c)]
    have := (mem_Wt (Lam.symm ζ).2.1).1 (Lam.symm ζ).2.2 c
    rw [this]; simp
  have g : Ec c (tc c ζ) = ∑ e, grc c (tc c ζ) e ^ 2 := by rw [Fintype.sum_prod_type]; rfl
  have s : ∑ e, ζ (e, c) ^ 2 = ∑ e, (Lam.symm ζ).2.1 (e, c) ^ 2 - 2 * ∑ e, grc c (tc c ζ) e * (Lam.symm ζ).2.1 (e, c) + ∑ e, grc c (tc c ζ) e ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun e _ => by rw [ztau ζ e c]; ring
  rw [s, o, g]
  have : 0 ≤ ∑ e, (Lam.symm ζ).2.1 (e, c) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith

theorem tau_sup (hnt : n ≤ t) (ζ : V1 n t) (x : Tx n t) : ‖cq (Lam.symm ζ).1 x‖ ^ 2 ≤ 162 * ∑ q, ζ q ^ 2 := by
  rw [← sum_co (cq_re _ _)]
  simp only [tau_co]
  calc _ ≤ ∑ c, 162 * ∑ e, ζ (e, c) ^ 2 := sum_le_sum fun c _ => (c_sup hnt c (tc c ζ) x).trans (mul_le_mul_of_nonneg_left (Ec_tc c ζ) (by norm_num))
    _ = _ := by rw [← mul_sum, sum_comm, ← Fintype.sum_prod_type (f := fun q : Lk n t × Fin 3 => ζ q ^ 2)]

/-- The deviation of the derivative of the chart from the identity. -/
noncomputable def EL (a : Wt n t) : V1 n t →ₗ[ℝ] V1 n t where
  toFun ζ q := co q.2 ((sg (cq a.1 q.1) - 1) • (cq (Lam.symm ζ).1 q.1.2 - Ts sp q.1.1 (f0 (Lam.symm ζ).1) q.1.2)
    + (cq (Lam.symm ζ).1 q.1.2 * cq a.1 q.1 - cq a.1 q.1 * Ts sp q.1.1 (f0 (Lam.symm ζ).1) q.1.2))
  map_add' v w := by
    funext q
    simp only [map_add, Prod.fst_add, Pi.add_apply, cq_add, PiLp.add_apply]
    rw [← co_add]; congr 1
    simp only [smul_sub, smul_add, add_mul, mul_add]; abel
  map_smul' r w := by
    funext q
    simp only [map_smul, Prod.smul_fst, Pi.smul_apply, cq_smul, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← co_smul']; congr 1
    simp only [smul_sub, smul_add, smul_mul_assoc, mul_smul_comm, smul_comm r (sg (cq a.1 q.1) - 1)]

theorem EL_ap (a : Wt n t) (ζ : V1 n t) (q : Lk n t × Fin 3) : EL a ζ q = co q.2 ((sg (cq a.1 q.1) - 1) • (cq (Lam.symm ζ).1 q.1.2 - Ts sp q.1.1 (f0 (Lam.symm ζ).1) q.1.2)
    + (cq (Lam.symm ζ).1 q.1.2 * cq a.1 q.1 - cq a.1 q.1 * Ts sp q.1.1 (f0 (Lam.symm ζ).1) q.1.2)) := rfl

/-- Derivative of the chart at the transverse fields. -/
theorem Pt_deriv (a : Wt n t) (h : ∀ e, ‖cq a.1 e‖ ≤ 1 / 4) :
    HasFDerivAt (Pt (n := n) (t := t)) (LinearMap.toContinuousLinearMap (LinearMap.id + EL a)) (Lam ((0 : V0 n t), a)) := by
  have q0 : qs (0 : ℍ[ℝ]) = 1 := by unfold qs sg; simp
  have back : Lam.symm (Lam ((0 : V0 n t), a)) = ((0 : V0 n t), a) := Lam.symm_apply_apply _
  rw [hasFDerivAt_pi']
  intro q
  let S : V1 n t →L[ℝ] V0 n t × Wt n t := (Lam (n := n) (t := t)).symm.toContinuousLinearMap
  let A : V1 n t →L[ℝ] ℍ[ℝ] := (cqL q.1.2).comp ((ContinuousLinearMap.fst ℝ _ _).comp S)
  let B : V1 n t →L[ℝ] ℍ[ℝ] := (cqL q.1).comp ((Wt n t).subtypeL.comp ((ContinuousLinearMap.snd ℝ _ _).comp S))
  let C : V1 n t →L[ℝ] ℍ[ℝ] := (TfL q.1).comp ((ContinuousLinearMap.fst ℝ _ _).comp S)
  obtain ⟨z, hz⟩ : ∃ z, z = Lam ((0 : V0 n t), a) := ⟨_, rfl⟩
  rw [← hz] at back ⊢
  have A0 : A z = 0 := by change cq (Lam.symm z).1 q.1.2 = 0; rw [back]; exact cq_zero _
  have C0 : C z = 0 := by change TfL q.1 (Lam.symm z).1 = 0; rw [back]; exact map_zero _
  have B0 : B z = cq a.1 q.1 := by change cq (Lam.symm z).2.1 q.1 = _; rw [back]
  have dd : ∀ T : V1 n t →L[ℝ] ℍ[ℝ], T z = 0 → HasFDerivAt (fun ζ => qs (T ζ)) T z := fun T hT => by
    have h : HasFDerivAt qs (ContinuousLinearMap.id ℝ ℍ[ℝ]) (T z) := by rw [hT]; exact qs_deriv0
    exact h.comp z T.hasFDerivAt
  have dB : ∃ L : V1 n t →L[ℝ] ℍ[ℝ], HasFDerivAt (fun ζ => qs (B ζ)) L z ∧ ∀ ζ, co q.2 (L ζ) = co q.2 (B ζ) := by
    have d : DifferentiableAt ℝ (fun ζ => qs (B ζ)) z := by
      have : DifferentiableAt ℝ qs (B z) := by
        rw [B0]; exact (qs_cd (lt_of_le_of_lt (h _) (by norm_num))).differentiableAt (by norm_num)
      exact this.comp z B.differentiableAt
    refine ⟨_, d.hasFDerivAt, fun ζ => ?_⟩
    have e1 := (coL q.2).hasFDerivAt.comp z d.hasFDerivAt
    have e2 : HasFDerivAt ((coL q.2) ∘ fun ζ => qs (B ζ)) ((coL q.2).comp B) z := by
      have : ((coL q.2) ∘ fun ζ => qs (B ζ)) = (coL q.2).comp B := by
        funext ζ
        change co q.2 (qs (B ζ)) = co q.2 (B ζ)
        unfold qs; rw [co_add]; 
        have : co q.2 ((sg (B ζ) : ℝ) : ℍ[ℝ]) = 0 := by rcases q with ⟨_, c⟩; fin_cases c <;> simp [co]
        rw [this, zero_add]
      rw [this]; exact ((coL q.2).comp B).hasFDerivAt
    exact congrArg (fun L : V1 n t →L[ℝ] ℝ => L ζ) (e1.unique e2)
  obtain ⟨L, dL, hL⟩ := dB
  have m := (coL q.2).hasFDerivAt.comp z (((dd A A0).mul' dL).mul' (dd C C0))
  have e : (fun ζ : V1 n t => Pt ζ q) = (coL q.2) ∘ fun ζ => qs (A ζ) * qs (B ζ) * qs (C ζ) := rfl
  change HasFDerivAt (fun ζ : V1 n t => Pt ζ q) _ z
  rw [e]
  refine m.congr_fderiv (ContinuousLinearMap.ext fun ζ => ?_)
  have k : Lam (Lam.symm ζ) = ζ := Lam.apply_symm_apply ζ
  obtain ⟨u, hu⟩ : ∃ u, u = Ts sp q.1.1 (f0 (Lam.symm ζ).1) q.1.2 := ⟨_, rfl⟩
  have hC : C ζ = -u := by rw [hu]; rfl
  have k' : ζ q = co q.2 (B ζ) - co q.2 u + co q.2 (A ζ) := by
    have : ζ q = co q.2 (cq (Lam.symm ζ).2.1 q.1 - cq (grL (Lam.symm ζ).1) q.1) := by
      conv_lhs => rw [← k, Lam_ap]
      unfold cq; rw [← iq_sub, co_iq]; rfl
    rw [this, cq_grL, co_sub, ← hu]
    change co q.2 (B ζ) - co q.2 (u - A ζ) = _
    rw [co_sub]; ring
  have m0 : ((fun ζ => qs (A ζ)) * fun ζ => qs (B ζ)) z = qs (cq a.1 q.1) := by
    change qs (A z) * qs (B z) = _
    rw [A0, B0, q0, one_mul]
  change _ = ζ q + EL a ζ q
  rw [EL_ap, k']
  simp only [m0, A0, B0, C0, q0, ContinuousLinearMap.comp_apply, _root_.add_apply, _root_.smul_apply, one_smul, MulOpposite.op_one]
  change co q.2 (qs (cq a.1 q.1) * C ζ + (L ζ + A ζ * qs (cq a.1 q.1))) = _
  rw [co_add, co_add, hL, hC, ← hu]
  change _ = _ + co q.2 ((sg (cq a.1 q.1) - 1) • (A ζ - u) + (A ζ * cq a.1 q.1 - cq a.1 q.1 * u))
  have s1 : qs (cq a.1 q.1) * -u = -(sg (cq a.1 q.1) • u) - cq a.1 q.1 * u := by
    unfold qs; rw [← Quaternion.coe_mul_eq_smul]; noncomm_ring
  have s2 : A ζ * qs (cq a.1 q.1) = sg (cq a.1 q.1) • A ζ + A ζ * cq a.1 q.1 := by
    unfold qs; rw [mul_add, ← Quaternion.coe_commutes, Quaternion.coe_mul_eq_smul]
  have s3 : (sg (cq a.1 q.1) - 1) • (A ζ - u) + (A ζ * cq a.1 q.1 - cq a.1 q.1 * u)
      = (-(sg (cq a.1 q.1) • u) - cq a.1 q.1 * u) + (sg (cq a.1 q.1) • A ζ + A ζ * cq a.1 q.1) + u - A ζ := by
    simp only [sub_smul, smul_sub, one_smul]; abel
  rw [s1, s2, s3]; simp only [co_sub, co_add]; ring

theorem co_abs (c : Fin 3) (q : ℍ[ℝ]) : |co c q| ≤ ‖q‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [nsq]
  fin_cases c <;> simp [co] <;> nlinarith [sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]

/-- Rows of the deviation. -/
theorem EL_sq (hnt : n ≤ t) (a : Wt n t) (h : ∀ e, ‖cq a.1 e‖ ≤ 1 / 4) (ζ : V1 n t) (q : Lk n t × Fin 3) :
    EL a ζ q ^ 2 ≤ 1100 * ‖cq a.1 q.1‖ ^ 2 * ∑ q, ζ q ^ 2 := by
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ∑ q, ζ q ^ 2 := ⟨_, rfl⟩
  have Z0 : 0 ≤ Z := by rw [hZ]; positivity
  obtain ⟨p, hp⟩ : ∃ p, p = cq a.1 q.1 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = Ts sp q.1.1 (f0 (Lam.symm ζ).1) q.1.2 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = cq (Lam.symm ζ).1 q.1.2 := ⟨_, rfl⟩
  have s : ∀ x, ‖cq (Lam.symm ζ).1 x‖ ≤ √(162 * Z) := fun x => Real.le_sqrt_of_sq_le (by rw [hZ]; exact tau_sup hnt ζ x)
  have nu : ‖u‖ ≤ √(162 * Z) := by rw [hu, Ts_nrm]; exact s _
  have nv : ‖v‖ ≤ √(162 * Z) := by rw [hv]; exact s _
  have np : ‖p‖ ≤ 1 / 4 := by rw [hp]; exact h _
  have r0 := Real.sqrt_nonneg (162 * Z)
  have n0 := norm_nonneg p
  rw [EL_ap, ← hp, ← hu, ← hv, ← hZ]
  have b : |co q.2 ((sg p - 1) • (v - u) + (v * p - p * u))| ≤ 5 / 2 * ‖p‖ * √(162 * Z) := by
    refine (co_abs _ _).trans ?_
    have b1 : ‖(sg p - 1) • (v - u)‖ ≤ ‖p‖ ^ 2 * (√(162 * Z) + √(162 * Z)) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (sg_near np) ((norm_sub_le _ _).trans (add_le_add nv nu)) (norm_nonneg _) (sq_nonneg _)
    have b2 : ‖v * p - p * u‖ ≤ ‖p‖ * (√(162 * Z) + √(162 * Z)) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      nlinarith [mul_le_mul_of_nonneg_left nv n0, mul_le_mul_of_nonneg_left nu n0]
    refine (norm_add_le _ _).trans ((add_le_add b1 b2).trans ?_)
    have := mul_le_mul_of_nonneg_right np (mul_nonneg n0 r0)
    nlinarith
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) b 2).trans ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg ‖p‖) Z0]

/-- Diagonal of the deviation. -/
theorem EL_diag (a : Wt n t) (h : ∀ e, ‖cq a.1 e‖ ≤ 1 / 4) (q : Lk n t × Fin 3) :
    |EL a (Pi.single q 1) q| ≤ ‖cq a.1 q.1‖ ^ 2 := by
  obtain ⟨e, c⟩ := q
  obtain ⟨ζ, hζ⟩ : ∃ ζ : V1 n t, ζ = Pi.single (e, c) 1 := ⟨_, rfl⟩
  have z : ∀ c', c' ≠ c → tc c' ζ = 0 := fun c' hc => by
    refine Ec_zero (c := c') (le_antisymm ((Ec_tc c' ζ).trans (le_of_eq ?_)) (Ec_nonneg _ _))
    refine sum_eq_zero fun e' _ => ?_
    rw [hζ, Pi.single_eq_of_ne]
    · norm_num
    · intro q; exact hc (Prod.ext_iff.1 q).2
  have one : ∑ e', ζ (e', c) ^ 2 = 1 := by
    rw [sum_eq_single e, hζ, Pi.single_eq_same, one_pow]
    · intro e' _ he
      rw [hζ, Pi.single_eq_of_ne]
      · norm_num
      · intro q; exact he (Prod.ext_iff.1 q).1
    · simp
  have D1 : |Dc e.1 c (tc c ζ) e.2| ≤ 1 := by
    have : Dc e.1 c (tc c ζ) e.2 ^ 2 ≤ 1 := by
      refine le_trans ?_ ((Ec_tc c ζ).trans one.le)
      exact (single_le_sum (f := fun x => Dc e.1 c (tc c ζ) x ^ 2) (fun _ _ => sq_nonneg _) (mem_univ e.2)).trans
        (single_le_sum (f := fun i => ∑ x, Dc i c (tc c ζ) x ^ 2) (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ e.1))
    exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  rw [← hζ, EL_ap]
  have uc : ∀ c', co c' (Ts sp e.1 (f0 (Lam.symm ζ).1) e.2) = sc e.1 c' e.2 * tc c' ζ (e.2 + es e.1) := fun c' => by
    rw [co_Ts]; congr 1; exact tau_co _ _ _
  have c1 : c + 1 ≠ c := by fin_cases c <;> decide
  have c2 : c + 2 ≠ c := by fin_cases c <;> decide
  have r1 : (cq (Lam.symm ζ).1 e.2).re = 0 := cq_re _ _
  have r2 : (Ts sp e.1 (f0 (Lam.symm ζ).1) e.2).re = 0 := Ts_re (fun x => cq_re _ _) _ _
  simp only [co_add, co_sub, co_smul']
  rw [co_mul r1 (cq_re _ _), co_mul (cq_re _ _) r2]
  simp only [uc, tau_co, z _ c1, z _ c2, Pi.zero_apply, mul_zero, zero_mul, sub_zero, add_zero]
  rw [abs_mul]
  calc _ ≤ ‖cq a.1 e‖ ^ 2 * 1 := by
        refine mul_le_mul (sg_near (h e)) ?_ (abs_nonneg _) (sq_nonneg _)
        rw [abs_sub_comm]; exact D1
    _ = _ := mul_one _

/-- Determinant of a perturbation of the identity with small rows. -/
theorem det_rows {ι : Type*} [Fintype ι] [DecidableEq ι] (E : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (w : ι → ℝ) (w0 : ∀ i, 0 ≤ w i)
    (h1 : ∀ x i, E x i ^ 2 ≤ 1100 * w i * ∑ j, x j ^ 2) (h2 : ∀ i, |E (Pi.single i 1) i| ≤ w i) (hs : ∑ i, w i ≤ 1 / 4400) :
    LinearMap.det (LinearMap.id + E) ≠ 0 ∧ |Real.log (|LinearMap.det (LinearMap.id + E)|)| ≤ 31000 * ∑ i, w i := by
  obtain ⟨R, hR⟩ : ∃ R, R = LinearMap.toMatrix' E := ⟨_, rfl⟩
  have en : ∀ i j, R i j = E (Pi.single j 1) i := fun i j => by rw [hR, LinearMap.toMatrix'_apply]
  have row : ∀ i, ∑ j, R i j ^ 2 ≤ 1100 * w i := fun i => by
    simp only [en]
    obtain ⟨T, hT⟩ : ∃ T, T = ∑ j, E (Pi.single j 1) i ^ 2 := ⟨_, rfl⟩
    obtain ⟨x, hx⟩ : ∃ x : ι → ℝ, x = fun j => E (Pi.single j 1) i := ⟨_, rfl⟩
    have e : E x i = T := by
      have : x = ∑ k, x k • Pi.single k (1 : ℝ) := by funext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [this, map_sum, Finset.sum_apply, hT]
      exact sum_congr rfl fun k _ => by rw [map_smul, Pi.smul_apply, smul_eq_mul, hx, sq]
    have f : ∑ k, x k ^ 2 = T := by rw [hT, hx]
    have q := h1 x i
    rw [e, f] at q
    have T0 : 0 ≤ T := by rw [hT]; positivity
    rw [← hT]
    by_contra v
    push Not at v
    have := w0 i
    nlinarith
  have hh : hs2 R ≤ 1100 * ∑ i, w i := by
    unfold hs2; rw [mul_sum]; exact sum_le_sum fun i _ => row i
  have op : ∀ x, ∑ i, (R.mulVec x) i ^ 2 ≤ 1 / 4 * ∑ i, x i ^ 2 := fun x => by
    have x0 : 0 ≤ ∑ i, x i ^ 2 := by positivity
    calc _ ≤ ∑ i, (∑ j, R i j ^ 2) * ∑ j, x j ^ 2 := sum_le_sum fun i _ => sum_mul_sq_le_sq_mul_sq _ _ _
      _ = hs2 R * ∑ j, x j ^ 2 := by rw [← sum_mul]; rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) x0
  have tr : |R.trace| ≤ ∑ i, w i := by
    unfold Matrix.trace
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ => ?_)
    rw [Matrix.diag_apply, en]; exact h2 q
  have J : LinearMap.det (LinearMap.id + E) = (1 + R).det := by
    rw [← LinearMap.det_toMatrix', map_add, LinearMap.toMatrix'_id, hR]
  obtain ⟨d1, d2⟩ := det_near op
  rw [J]
  refine ⟨d1, ?_⟩
  have := sum_nonneg fun i (_ : i ∈ univ) => w0 i
  rw [abs_le] at d2 tr ⊢
  constructor <;> linarith [d2.1, d2.2, tr.1, tr.2]

theorem trip (f : Lk n t → ℝ) : ∑ q : Lk n t × Fin 3, f q.1 = 3 * ∑ e, f e := by
  rw [Fintype.sum_prod_type, mul_sum]; refine sum_congr rfl fun e _ => ?_
  simp

/-- The Jacobian factor. -/
theorem Jc_bd (hnt : n ≤ t) (a : Wt n t) (h : ∀ e, ‖cq a.1 e‖ ≤ 1 / 4) (hs : ∑ e, ‖cq a.1 e‖ ^ 2 ≤ 1 / 13200) :
    0 < Jc a ∧ |Real.log (Jc a)| ≤ 95000 * ∑ e, ‖cq a.1 e‖ ^ 2 := by
  classical
  have T := trip fun e : Lk n t => ‖cq a.1 e‖ ^ 2
  obtain ⟨d1, d2⟩ := det_rows (EL a) (fun q => ‖cq a.1 q.1‖ ^ 2) (fun _ => sq_nonneg _) (EL_sq hnt a h) (fun q => EL_diag a h q) (by rw [T]; linarith)
  have J : Jc a = |LinearMap.det (LinearMap.id + EL a)| := by
    unfold Jc
    rw [(Pt_deriv a h).fderiv, ContinuousLinearMap.det]; rfl
  rw [J]
  rw [T] at d2
  have := sum_nonneg fun e (_ : e ∈ univ) => sq_nonneg ‖cq a.1 e‖
  exact ⟨abs_pos.2 d1, d2.trans (by linarith)⟩

/-- **The density of the chart** is a constant times `exp (O (∑ |a|²))`. -/
theorem dens (hnt : n ≤ t) (a : Wt n t) (h : ∀ e, ‖cq a.1 e‖ ≤ 1 / 4) (hs : ∑ e, ‖cq a.1 e‖ ^ 2 ≤ 1 / 13200) :
    ∃ j, |j| ≤ 100000 * ∑ e, ‖cq a.1 e‖ ^ 2 ∧ Jc a * ∏ e, dr (cq a.1 e) = jg 1 ^ Fintype.card (Lk n t) * Real.exp j := by
  obtain ⟨p, b⟩ := Jc_bd hnt a h hs
  have d : ∀ e, ∃ r, |r| ≤ ‖cq a.1 e‖ ^ 2 ∧ dr (cq a.1 e) = jg 1 * Real.exp r := fun e => by
    have n0 := norm_nonneg (cq a.1 e)
    obtain ⟨y, hy⟩ : ∃ y, y = ‖cq a.1 e‖ ^ 2 := ⟨_, rfl⟩
    have y0 : 0 ≤ y := by rw [hy]; positivity
    have y1 : y ≤ 1 / 16 := by rw [hy]; nlinarith [h e]
    have pos : 0 < 1 - y := by linarith
    refine ⟨-Real.log (1 - y) / 2, ?_, ?_⟩
    · rw [← hy]
      have a1 := Real.log_le_sub_one_of_pos pos
      have a2 := Real.one_sub_inv_le_log_of_pos pos
      have a3 : (1 - y)⁻¹ ≤ 1 + 2 * y := by rw [inv_le_iff_one_le_mul₀ pos]; nlinarith
      rw [abs_le]; constructor <;> linarith
    · unfold dr
      rw [← hy]; congr 1
      rw [neg_div, Real.exp_neg, ← Real.log_sqrt pos.le, Real.exp_log (Real.sqrt_pos.2 pos)]
  choose r r1 r2 using d
  refine ⟨Real.log (Jc a) + ∑ e, r e, ?_, ?_⟩
  · have : |∑ e, r e| ≤ ∑ e, ‖cq a.1 e‖ ^ 2 := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => r1 e)
    have q : 0 ≤ ∑ e, ‖cq a.1 e‖ ^ 2 := by positivity
    refine (abs_add_le _ _).trans ?_
    linarith
  · simp only [r2]
    rw [prod_mul_distrib, prod_const, card_univ, ← Real.exp_sum, Real.exp_add, Real.exp_log p]; ring

end P4.Tor
