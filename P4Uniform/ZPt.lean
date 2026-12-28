import P4Uniform.ZJac

/-!
# The exponent in whitened coordinates
-/

open Quaternion Finset MeasureTheory ENNReal

namespace P4.Tor
variable {n t : ℕ} [NeZero n] [NeZero t]

theorem cul_smul (r : ℝ) (a : V1 n t) (i j : Fin 3) (x : Tx n t) : cul (r • a) i j x = r • cul a i j x := by
  unfold cul
  simp only [map_smul, PiLp.smul_apply, cq_smul, smul_sub]

theorem bra_smul (r : ℝ) (a : V1 n t) (i j : Fin 3) (x : Tx n t) : bra (r • a) i j x = r ^ 2 • bra a i j x := by
  unfold bra
  simp only [map_smul, PiLp.smul_apply, cq_smul, smul_mul_smul_comm, ← smul_sub, Quaternion.im_smul, sq]

theorem Cu_smul (r : ℝ) (a : V1 n t) : Cu (r • a) = r ^ 3 * Cu a := by
  have : ∀ i j, cu1 (r • a) i j = r ^ 3 * cu1 a i j := fun i j => by
    unfold cu1
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [cul_smul, bra_smul, real_inner_smul_left, real_inner_smul_right]; ring
  unfold Cu; rw [this, this, this]; ring

omit [NeZero n] [NeZero t] in
/-- Sum of squares of the links. -/
theorem sq_links (a : V1 n t) (e : Lk n t) : ‖cq a e‖ ^ 2 = ∑ c, a (e, c) ^ 2 := by
  rw [← sum_co (cq_re _ _)]
  exact sum_congr rfl fun c _ => by unfold cq; rw [co_iq]

theorem Psi_co (s : X3 n t) (e : Lk n t) (c : Fin 3) : (Psi s).1 (e, c) = Lw c e (cl3 c s) := rfl

theorem four_links (a : V1 n t) (e : Lk n t) : ‖cq a e‖ ^ 4 ≤ 3 * ∑ c, a (e, c) ^ 4 := by
  rw [show ‖cq a e‖ ^ 4 = (‖cq a e‖ ^ 2) ^ 2 by ring, sq_links]
  refine sq_sum_le_card_mul_sum_sq.trans (le_of_eq ?_)
  simp only [card_univ, Fintype.card_fin, ← pow_mul]; norm_num

/-- Sup bound for transverse fields. -/
theorem sup_links (hnt : n ≤ t) (a : Wt n t) (e : Lk n t) : ‖cq a.1 e‖ ^ 2 ≤ 162 * Kn (fa a) := by
  rw [sq_links]
  change _ ≤ 162 * Kn (fun i => f1 i a.1)
  rw [Kn_col, mul_sum]
  refine sum_le_sum fun c _ => (c_sup hnt c (fun x => a.1 ((e.1, x), c)) e.2).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact single_le_sum (f := fun j => Ec c fun x => a.1 ((j, x), c)) (fun _ _ => Ec_nonneg _ _) (mem_univ e.1)

/-- `ℓ²` bound for transverse fields. -/
theorem two_links (a : Wt n t) : ∑ e, ‖cq a.1 e‖ ^ 2 ≤ (n : ℝ) ^ 2 * Kn (fa a) := by
  simp only [sq_links]
  change _ ≤ _ * Kn (fun i => f1 i a.1)
  rw [Kn_col, sum_comm, mul_sum]
  refine sum_le_sum fun c _ => ?_
  rw [Fintype.sum_prod_type, mul_sum]
  exact sum_le_sum fun j _ => c_two c fun x => a.1 ((j, x), c)

section
variable (hnt : n ≤ t) {M : ℝ} (hM : (n : ℝ) ≤ M)

/-- The remainder form controls the links. -/
theorem UF_links (s : X3 n t) : ∑ e, ‖cq (Psi s).1 e‖ ^ 2 ≤ UF (qF hnt hM) s ∧ ∑ e, ‖cq (Psi s).1 e‖ ^ 4 ≤ 3 * UF (qF hnt hM) s
    ∧ ∑ e, ‖cq (Psi s).1 e‖ ^ 4 / 3 + ∑ e, ‖cq (Psi s).1 e‖ ^ 2 ≤ UF (qF hnt hM) s := by
  have U : UF (qF hnt hM) s = ∑ e, ∑ c, (Psi s).1 (e, c) ^ 4 + ∑ e, ∑ c, (Psi s).1 (e, c) ^ 2 := by
    unfold UF
    rw [sum_comm, ← sum_add_distrib]
    exact sum_congr rfl fun e _ => sum_add_distrib
  have a : ∑ e, ‖cq (Psi s).1 e‖ ^ 2 = ∑ e, ∑ c, (Psi s).1 (e, c) ^ 2 := sum_congr rfl fun e _ => sq_links _ _
  have b : ∑ e, ‖cq (Psi s).1 e‖ ^ 4 ≤ 3 * ∑ e, ∑ c, (Psi s).1 (e, c) ^ 4 := by rw [mul_sum]; exact sum_le_sum fun e _ => four_links _ _
  have p1 : 0 ≤ ∑ e, ∑ c, (Psi s).1 (e, c) ^ 4 := by positivity
  have p2 : 0 ≤ ∑ e, ∑ c, (Psi s).1 (e, c) ^ 2 := by positivity
  rw [U, a, ← sum_div]
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- The exponent of the density relative to the Gaussian. -/
noncomputable def FF (β : ℝ) (a : Wt n t) : ℝ := Real.log (Jc a * ∏ e, dr (cq a.1 e) / jg 1) - β * Sa a.1 + β * Kn (fa a) / 2

theorem prod_dr (a : Wt n t) : ∏ e, dr (cq a.1 e) / jg 1 = (∏ e, dr (cq a.1 e)) / jg 1 ^ Fintype.card (Lk n t) := by
  simp only [div_eq_mul_inv]; rw [prod_mul_distrib, prod_const, card_univ, inv_pow]

/-- **The exponent in whitened coordinates.** -/
theorem FF_near {β : ℝ} (hβ : 0 < β) (s : X3 n t) (h : ∀ e, ‖cq ((√β)⁻¹ • Psi s).1 e‖ ≤ 1 / 4)
    (hs : ∑ e, ‖cq ((√β)⁻¹ • Psi s).1 e‖ ^ 2 ≤ 1 / 13200) :
    |FF β ((√β)⁻¹ • Psi s) + (√β)⁻¹ * PF (QF hnt hM) s| ≤ 107000 / β * UF (qF hnt hM) s
      ∧ Jc ((√β)⁻¹ • Psi s) * (∏ e, dr (cq ((√β)⁻¹ • Psi s).1 e)) * Real.exp (-(β * Sa ((√β)⁻¹ • Psi s).1))
        = jg 1 ^ Fintype.card (Lk n t) * Real.exp (FF β ((√β)⁻¹ • Psi s)) * wg β ((√β)⁻¹ • Psi s) := by
  obtain ⟨g, hg⟩ : ∃ g, g = (√β)⁻¹ := ⟨_, rfl⟩
  have g2 : g ^ 2 = β⁻¹ := by rw [hg, inv_pow, Real.sq_sqrt hβ.le]
  rw [← hg] at h hs ⊢
  obtain ⟨a, ha⟩ : ∃ a, a = g • Psi s := ⟨_, rfl⟩
  rw [← ha] at h hs ⊢
  obtain ⟨j, j1, j2⟩ := dens hnt a h hs
  have J := pow_pos jg_pos (Fintype.card (Lk n t))
  have lg : Real.log (Jc a * ∏ e, dr (cq a.1 e) / jg 1) = j := by
    rw [prod_dr, ← mul_div_assoc, j2, mul_div_cancel_left₀ _ J.ne', Real.log_exp]
  have A := act_exp a h
  have C : Cu a.1 = g ^ 3 * PF (QF hnt hM) s := by rw [ha, ← Cu_PF hnt hM s]; exact Cu_smul g _
  have nn : ∀ e, ‖cq a.1 e‖ = |g| * ‖cq (Psi s).1 e‖ := fun e => by
    rw [ha]; change ‖cq (g • (Psi s).1) e‖ = _; rw [cq_smul, norm_smul, Real.norm_eq_abs]
  have s2 : ∑ e, ‖cq a.1 e‖ ^ 2 = β⁻¹ * ∑ e, ‖cq (Psi s).1 e‖ ^ 2 := by
    rw [mul_sum]; exact sum_congr rfl fun e _ => by rw [nn, mul_pow, sq_abs, g2]
  have s4 : ∑ e, ‖cq a.1 e‖ ^ 4 = β⁻¹ * β⁻¹ * ∑ e, ‖cq (Psi s).1 e‖ ^ 4 := by
    rw [mul_sum]; exact sum_congr rfl fun e _ => by rw [nn, mul_pow, show |g| ^ 4 = (|g| ^ 2) ^ 2 by ring, sq_abs, g2]; ring
  obtain ⟨-, -, U⟩ := UF_links hnt hM s
  rw [← sum_div] at U
  refine ⟨?_, ?_⟩
  · unfold FF
    rw [lg]
    have e : j - β * Sa a.1 + β * Kn (fa a) / 2 + g * PF (QF hnt hM) s = j - β * (Sa a.1 - Kn (fa a) / 2 - Cu a.1) := by
      have : β * Cu a.1 = g * PF (QF hnt hM) s := by
        rw [C, show g ^ 3 = g ^ 2 * g by ring, g2]; field_simp
      linear_combination -this
    rw [e]
    have b1 : |β * (Sa a.1 - Kn (fa a) / 2 - Cu a.1)| ≤ β⁻¹ * (2304 * ∑ e, ‖cq (Psi s).1 e‖ ^ 4) := by
      rw [abs_mul, abs_of_pos hβ]
      refine (mul_le_mul_of_nonneg_left A hβ.le).trans (le_of_eq ?_)
      rw [s4]; field_simp
    rw [s2] at j1
    refine (abs_sub _ _).trans ((add_le_add j1 b1).trans ?_)
    have q : 0 ≤ β⁻¹ := (inv_pos.2 hβ).le
    have p2 : 0 ≤ ∑ e, ‖cq (Psi s).1 e‖ ^ 2 := by positivity
    have p4 : 0 ≤ ∑ e, ‖cq (Psi s).1 e‖ ^ 4 := by positivity
    calc _ = β⁻¹ * (100000 * ∑ e, ‖cq (Psi s).1 e‖ ^ 2 + 2304 * ∑ e, ‖cq (Psi s).1 e‖ ^ 4) := by ring
      _ ≤ β⁻¹ * (107000 * UF (qF hnt hM) s) := mul_le_mul_of_nonneg_left (by linarith) q
      _ = _ := by rw [div_eq_mul_inv]; ring
  · unfold FF wg
    rw [lg, j2, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2; ring

/-- Size of the cubic form. -/
theorem PF_abs (s : X3 n t) {r : ℝ} (r0 : 0 ≤ r) (h : Kn (fa (Psi s)) ≤ r ^ 2) : |PF (QF hnt hM) s| ≤ 6 * (KT * √M * r ^ 3) := by
  have M0 : 0 ≤ M := (Nat.cast_nonneg n).trans hM
  have P0 : PF (QF hnt hM) 0 = 0 := by have := PF_neg (QF hnt hM) 0; rw [neg_zero] at this; linarith
  have G0 : GF (QF hnt hM) 0 = 0 := by
    unfold GF Cub.G Cub.g1 Cub.g2 Cub.g3
    simp [show ∀ c, cl3 c (0 : X3 n t) = 0 from fun c => by ext (j | j | t) <;> rfl]
  have := PF_incr (QF hnt hM) (fun j => (m0_pos j).le) (fun j => (k1_pos j).le) KT0 M0 0 s le_rfl r0
    (by unfold Nsq; simp) (by rw [Nsq_all]; exact h)
  rw [zero_add, P0, G0] at this
  simpa using this

theorem UF_abs (s : X3 n t) {r : ℝ} (h : Kn (fa (Psi s)) ≤ r) : UF (qF hnt hM) s ≤ KT * M * r ^ 2 + KT * M ^ 2 * r :=
  UF_le (qF hnt hM) (fun j => (m0_pos j).le) (fun j => (k1_pos j).le) KT0 ((Nat.cast_nonneg n).trans hM) s (by rw [Nsq_all]; exact h)

end

/-! ### Measurability -/

theorem continuous_St : Continuous fun U : Lk n t → SU2 => St fun i x => U (i, x) := by
  have c : ∀ e, Continuous fun U : Lk n t → SU2 => (U e : ℍ[ℝ]) := fun e => continuous_subtype_val.comp (continuous_apply e)
  have d : ∀ i j x, Continuous fun U : Lk n t → SU2 => ‖Fd (fun i x => U (i, x)) i j x‖ ^ 2 := fun i j x =>
    (((c _).mul (c _)).sub (continuous_const.mul ((c _).mul (c _)))).norm.pow 2
  unfold St
  exact (((continuous_finsetSum _ fun x _ => d 0 1 x).add (continuous_finsetSum _ fun x _ => d 0 2 x)).add (continuous_finsetSum _ fun x _ => d 1 2 x)).div_const 2

theorem measurable_rbQ : Measurable fun a : Wt n t => rb (QQ 1 a.1) :=
  (measurable_pi_lambda _ fun e => (measurable_pi_apply e).mul_const _ : Measurable (rb (n := n) (t := t))).comp ((measurable_QQ 1).comp measurable_subtype_coe)

theorem measurable_Sa : Measurable fun a : Wt n t => Sa a.1 := continuous_St.measurable.comp measurable_rbQ

theorem measurable_Jc : Measurable (Jc (n := n) (t := t)) := by
  have l : Measurable fun a : Wt n t => Lam ((0 : V0 n t), a) := (Lam.continuous.comp (continuous_const.prodMk continuous_id)).measurable
  have := (ContinuousLinearMap.continuous_det (𝕜 := ℝ) (E := V1 n t)).measurable.comp ((measurable_fderiv ℝ (Pt (n := n) (t := t))).comp l)
  unfold Jc
  exact this.abs

theorem measurable_drp : Measurable fun a : Wt n t => ∏ e, dr (cq a.1 e) := by
  refine Finset.measurable_prod _ fun e _ => ?_
  have c : Continuous fun a : Wt n t => cq a.1 e := (continuous_cq e).comp continuous_subtype_val
  unfold dr
  exact ((measurable_const.sub ((c.norm.pow 2).measurable)).sqrt.inv).const_mul _

end P4.Tor
