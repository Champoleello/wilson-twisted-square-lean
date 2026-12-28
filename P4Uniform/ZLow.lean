import P4Uniform.ZInt

/-!
# Lower bound for the chart integral
-/

open Quaternion Finset MeasureTheory ENNReal ProbabilityTheory

namespace P4

/-- The Gaussian is even. -/
theorem nu3_neg {J T : Type*} [Fintype J] [Fintype T] {μ : J → ℝ} {κ : T → ℝ} (hμ : ∀ j, 0 < μ j) (hκ : ∀ t, 0 < κ t) :
    MeasurePreserving (fun s : (J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)) → ℝ => -s) (nu3 μ κ) (nu3 μ κ) := by
  refine ⟨measurable_neg, ?_⟩
  obtain ⟨Φ, h1, h2⟩ := whiten3 hμ hκ
  have mΦ : Measurable Φ := Φ.continuous_of_finiteDimensional.measurable
  have mg := measurable_gl (J := J) (T := T) mΦ
  have g : (gm ((J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)))).map (fun v => -v) = gm _ := by
    have := (measurePreserving_pi (fun _ : (J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)) => gaussianReal 0 1) (fun _ => gaussianReal 0 1)
      (f := fun _ x => -x) fun _ => ⟨measurable_neg, by simpa using gaussianReal_map_neg (μ := 0) (v := 1)⟩).map_eq
    exact this
  unfold nu3
  conv_rhs => rw [← h2, ← g]
  rw [← h2, Measure.map_map measurable_neg mg, Measure.map_map mg measurable_neg]
  congr 1; funext v
  simp only [Function.comp_apply]
  ext (⟨j, c⟩ | ⟨j, c⟩ | ⟨t, c⟩) <;> simp [gl, cl_neg]

theorem ofReal_int_le {X : Type*} [MeasurableSpace X] {ν : Measure X} {f : X → ℝ} (hf : Integrable f ν) :
    ENNReal.ofReal (∫ x, f x ∂ν) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂ν := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf]
  have : (∫⁻ x, ENNReal.ofReal (f x) ∂ν) ≠ ⊤ := by
    refine ne_top_of_le_ne_top hf.2.ne (lintegral_mono fun x => ?_)
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  exact (ENNReal.ofReal_le_ofReal (sub_le_self _ toReal_nonneg)).trans (ENNReal.ofReal_toReal this).le

theorem int_three {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν] {f g : X → ℝ} {a b : ℝ} (hf : Integrable f ν) (hg : Integrable g ν) :
    ∫ x, (1 - a * f x - b * g x) ∂ν = ν.real Set.univ - a * ∫ x, f x ∂ν - b * ∫ x, g x ∂ν := by
  have h1 : Integrable (fun x => 1 - a * f x) ν := (integrable_const _).sub (hf.const_mul a)
  rw [integral_sub h1 (hg.const_mul b), integral_sub (integrable_const _) (hf.const_mul a), integral_const_mul, integral_const_mul]
  simp

namespace Tor
variable {n t : ℕ} [NeZero n] [NeZero t]
variable (hnt : n ≤ t) {M : ℝ} (hM : (n : ℝ) ≤ M) (μ : Measure (Wt n t)) [μ.IsAddHaarMeasure]
variable (tM : (t : ℝ) ≤ M) (M1 : 1 ≤ M) {A β : ℝ} (hA : 8 * KT ≤ A) (hβ : CI A * M ^ 5 ≤ β)

/-- Ball of the energy. -/
def Bl (n t : ℕ) [NeZero n] [NeZero t] (M : ℝ) : Set (X3 n t) := {s | Kn (fa (Psi s)) ≤ 8 * KT * M ^ 3}

theorem Bl_meas (M : ℝ) : MeasurableSet (Bl n t M) := (isClosed_le (continuous_Kn.comp Psi.continuous) continuous_const).measurableSet

include hM tM M1 in
theorem Bl_mass : 1 - 1 / M ≤ (nuT n t).real (Bl n t M) := by
  have K1 := KT1
  have K0 : 0 < KT := by linarith
  have M0 : 0 < M := by linarith
  obtain ⟨c1, c2, c3⟩ := cards (n := n) (t := t) hM tM
  have m3 : M ≤ KT * M ^ 3 := by nlinarith [pow_le_pow_right₀ M1 (show 1 ≤ 3 by norm_num), pow_pos M0 3]
  have T : nuT n t (Bl n t M)ᶜ ≤ ENNReal.ofReal (1 / M) := by
    have E := exp_N (μ := m0) (κ := k1 n t) (fun j => m0_pos j) (fun j => k1_pos j)
    calc nuT n t (Bl n t M)ᶜ = ∫⁻ s in (Bl n t M)ᶜ, 1 ∂nuT n t := by simp
      _ ≤ ∫⁻ s in (Bl n t M)ᶜ, ENNReal.ofReal (Real.exp (-(2 * KT * M ^ 3))) * ENNReal.ofReal (Real.exp (Nsq (fun p : Empty × Fin 3 => m0 p.1) (fun p : Fin (Nm n t) × Fin 3 => k1 n t p.1) s / 4)) ∂nuT n t := by
          refine setLIntegral_mono' (Bl_meas M).compl fun s hs => ?_
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, Nsq_all, ENNReal.one_le_ofReal]
          refine Real.one_le_exp ?_
          have : 8 * KT * M ^ 3 < Kn (fa (PsL s)) := not_le.1 hs
          linarith
      _ ≤ ENNReal.ofReal (Real.exp (-(2 * KT * M ^ 3))) * ENNReal.ofReal (2 ^ Fintype.card ((Empty × Fin 3) ⊕ ((Empty × Fin 3) ⊕ (Fin (Nm n t) × Fin 3)))) := by
          refine (setLIntegral_le_lintegral _ _).trans ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul_right E _
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
          refine ENNReal.ofReal_le_ofReal ?_
          have two : (2 : ℝ) ^ Fintype.card ((Empty × Fin 3) ⊕ ((Empty × Fin 3) ⊕ (Fin (Nm n t) × Fin 3))) ≤ Real.exp (KT * M ^ 3) := by
            calc _ ≤ Real.exp 1 ^ Fintype.card ((Empty × Fin 3) ⊕ ((Empty × Fin 3) ⊕ (Fin (Nm n t) × Fin 3))) :=
                  pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
              _ = Real.exp (Fintype.card ((Empty × Fin 3) ⊕ ((Empty × Fin 3) ⊕ (Fin (Nm n t) × Fin 3)))) := by rw [← Real.exp_nat_mul, mul_one]
              _ ≤ _ := Real.exp_le_exp.2 c3
          calc _ ≤ Real.exp (-(2 * KT * M ^ 3)) * Real.exp (KT * M ^ 3) := mul_le_mul_of_nonneg_left two (Real.exp_pos _).le
            _ = Real.exp (-(KT * M ^ 3)) := by rw [← Real.exp_add]; congr 1; ring
            _ ≤ Real.exp (-M) := Real.exp_le_exp.2 (by linarith)
            _ ≤ 1 / M := by
                rw [Real.exp_neg, one_div]
                exact inv_anti₀ M0 (by linarith [Real.add_one_le_exp M])
  have r : (nuT n t).real (Bl n t M)ᶜ ≤ 1 / M := ENNReal.toReal_le_of_le_ofReal (by positivity) T
  rw [probReal_compl_eq_one_sub (Bl_meas M)] at r
  linarith

include hnt hM tM M1 hA hβ

/-- The ball lies in the region of integration. -/
theorem Bl_sub : Bl n t M ⊆ Rg n t β (A * M ^ 3 / β) (8 * (A * M ^ 3 / β)) := by
  obtain ⟨β0, -, -, b3, b4, -⟩ := small hA M1 hβ
  have K1 := KT1
  have K0 : 0 < KT := by linarith
  have M0 : 0 < M := by linarith
  have A0 : 0 < A := by linarith
  intro s hs
  obtain ⟨a, ha⟩ : ∃ a, a = (√β)⁻¹ • Psi s := ⟨_, rfl⟩
  have ks := Kn_scale β0 s
  rw [← ha] at ks
  have k0 : Kn (fa a) ≤ 8 * KT * M ^ 3 / β := by rw [ks]; exact div_le_div_of_nonneg_right hs β0.le
  have k1 : 8 * KT * M ^ 3 / β ≤ A * M ^ 3 / β := by gcongr
  have kp := Kn_nonneg a
  have e1 : A * M ^ 3 / β ≤ 1 / 10 ^ 20 := by
    refine le_trans ?_ b3
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ M1)
  have sm : ∀ e, ‖cq a.1 e‖ ≤ 1 / 4 := fun e => by
    refine le_of_sq_le_sq ((sup_links hnt a e).trans ?_) (by norm_num)
    linarith
  have n2 : (n : ℝ) ^ 2 * Kn (fa a) ≤ 1 / 10 ^ 20 :=
    (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg n) hM 2) (k0.trans k1) kp (by positivity)).trans b3
  unfold Rg
  simp only [Set.mem_setOf_eq]
  rw [← ha]
  refine ⟨⟨sm, by linarith⟩, ?_⟩
  have E := (abs_le.1 (act_exp a sm)).2
  have four : ∑ e, ‖cq a.1 e‖ ^ 4 ≤ 1 / 10 ^ 10 * Kn (fa a) := by
    calc _ ≤ ∑ e, 162 * Kn (fa a) * ‖cq a.1 e‖ ^ 2 := sum_le_sum fun e _ => by
          rw [show ‖cq a.1 e‖ ^ 4 = ‖cq a.1 e‖ ^ 2 * ‖cq a.1 e‖ ^ 2 by ring]
          exact mul_le_mul_of_nonneg_right (sup_links hnt a e) (sq_nonneg _)
      _ = 162 * Kn (fa a) * ∑ e, ‖cq a.1 e‖ ^ 2 := by rw [mul_sum]
      _ ≤ 162 * Kn (fa a) * (1 / 10 ^ 20) := mul_le_mul_of_nonneg_left ((two_links a).trans n2) (by positivity)
      _ ≤ _ := by linarith
  have cu : Cu a.1 ≤ M ^ 3 / β := by
    obtain ⟨r, hr⟩ : ∃ r, r = √(8 * KT * M ^ 3) := ⟨_, rfl⟩
    have r0 : 0 ≤ r := by rw [hr]; positivity
    have r2 : r ^ 2 = 8 * KT * M ^ 3 := by rw [hr]; exact Real.sq_sqrt (by positivity)
    have P := (le_abs_self _).trans (PF_abs hnt hM s r0 (by rw [r2]; exact hs))
    have C : Cu a.1 = (√β)⁻¹ ^ 3 * PF (QF hnt hM) s := by rw [ha, ← Cu_PF hnt hM s]; exact Cu_smul _ _
    have g2 : (√β)⁻¹ ^ 2 = β⁻¹ := by rw [inv_pow, Real.sq_sqrt β0.le]
    have g0 : 0 ≤ (√β)⁻¹ := by positivity
    have key : (√β)⁻¹ * (6 * (KT * √M * r ^ 3)) ≤ M ^ 3 := by
      refine le_of_sq_le_sq ?_ (by positivity)
      calc _ = (√β)⁻¹ ^ 2 * (36 * KT ^ 2 * (√M) ^ 2 * (r ^ 2) ^ 3) := by ring
        _ = β⁻¹ * (18432 * KT ^ 5 * M ^ 4) * M ^ 6 := by rw [g2, r2, Real.sq_sqrt M0.le]; ring
        _ ≤ 1 * M ^ 6 := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [inv_mul_le_iff₀ β0, mul_one]
            refine le_trans ?_ b4
            have : 0 ≤ KT ^ 5 * M ^ 4 := by positivity
            nlinarith
        _ = _ := by ring
    calc Cu a.1 = β⁻¹ * ((√β)⁻¹ * PF (QF hnt hM) s) := by rw [C, ← g2]; ring
      _ ≤ β⁻¹ * M ^ 3 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left P g0).trans key) (by positivity)
      _ = _ := by rw [inv_mul_eq_div]
  have m3 : M ^ 3 / β ≤ KT * M ^ 3 / β := by gcongr; exact le_mul_of_one_le_left (by positivity) K1
  have k3 : 8 * KT * M ^ 3 / β = 8 * (KT * M ^ 3 / β) := by ring
  have kk : 0 ≤ KT * M ^ 3 / β := by positivity
  rw [k3] at k0 k1
  linarith

/-- **Lower bound for the chart integral.** -/
theorem Ich_ge : ENNReal.ofReal (jg 1 ^ Fintype.card (Lk n t)) * ZW μ β * ENNReal.ofReal (1 - 2 / M) ≤
    Ich μ β (A * M ^ 3 / β) (8 * (A * M ^ 3 / β)) := by
  obtain ⟨β0, -, -, b3, -, b5⟩ := small hA M1 hβ
  have K1 := KT1
  have K0 : 0 < KT := by linarith
  have M0 : 0 < M := by linarith
  have A0 : 0 < A := by linarith
  have e0 : 0 ≤ A * M ^ 3 / β := by positivity
  have n2 : (n : ℝ) ^ 2 * (8 * (A * M ^ 3 / β)) ≤ 1 / 13200 := by
    have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg n) hM 2) e0
    linarith
  rw [Ich_eq hnt μ β0 n2]
  refine mul_le_mul_right ?_ _
  have sub := Bl_sub hnt hM tM M1 hA hβ
  obtain ⟨c1, c2, c3⟩ := cards (n := n) (t := t) hM tM
  have s0 : 0 ≤ 107000 / β := by positivity
  obtain ⟨iP, -⟩ := int_PF (Q := QF hnt hM) (A := 1) (τ := 0) (σ := 0) (fun j => m0_pos j) (fun j => k1_pos j) K1 le_rfl M1
    (by rw [abs_zero]; unfold cS cA; positivity) le_rfl (by unfold cS cA; positivity)
  have mU := mom_UF (q := qF hnt hM) (fun j => m0_pos j) (fun j => k1_pos j) KT0
  have U0 := fun s => UF_nonneg (qF hnt hM) s
  have iU : Integrable (UF (qF hnt hM)) (nuT n t) := by
    refine ⟨(measurable_UF (qF hnt hM)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall U0)]
    exact mU.trans_lt ENNReal.ofReal_lt_top
  have EU : ∫ s, UF (qF hnt hM) s ∂nuT n t ≤ 300 * KT ^ 3 * M ^ 3 := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall U0) (measurable_UF (qF hnt hM)).aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (mU.trans (ENNReal.ofReal_le_ofReal ?_))
    have k : 96 * KT ^ 2 + 4 * KT ≤ 100 * KT ^ 2 := by nlinarith
    calc _ ≤ 3 * ((KT * M ^ 3) * (100 * KT ^ 2)) := by gcongr
      _ = _ := by ring
  have mB := Bl_meas (n := n) (t := t) M
  have sym : ∫ s in Bl n t M, PF (QF hnt hM) s ∂nuT n t = 0 := by
    have mp := nu3_neg (μ := m0) (κ := k1 n t) (fun j => m0_pos j) (fun j => k1_pos j)
    have pre : (fun s : X3 n t => -s) ⁻¹' Bl n t M = Bl n t M := by
      ext s
      change Kn (fa (Psi (-s))) ≤ _ ↔ Kn (fa (Psi s)) ≤ _
      rw [map_neg, ← neg_one_smul ℝ (Psi s), Kn_smul]; norm_num
    have := mp.setIntegral_preimage_emb (MeasurableEquiv.neg _).measurableEmbedding (PF (QF hnt hM)) (Bl n t M)
    rw [pre] at this
    simp only [PF_neg (QF hnt hM), integral_neg] at this
    linarith
  have i1 : Integrable (fun s => 1 - (√β)⁻¹ * PF (QF hnt hM) s - 107000 / β * UF (qF hnt hM) s) (nuT n t) :=
    ((integrable_const _).sub (iP.const_mul _)).sub (iU.const_mul _)
  have low : 1 - 2 / M ≤ ∫ s in Bl n t M, (1 - (√β)⁻¹ * PF (QF hnt hM) s - 107000 / β * UF (qF hnt hM) s) ∂nuT n t := by
    rw [int_three iP.integrableOn iU.integrableOn, sym, mul_zero, sub_zero]
    have a := Bl_mass (n := n) (t := t) hM tM M1
    have b : ∫ s in Bl n t M, UF (qF hnt hM) s ∂nuT n t ≤ 300 * KT ^ 3 * M ^ 3 := (setIntegral_le_integral iU (.of_forall U0)).trans EU
    have c : 107000 / β * (300 * KT ^ 3 * M ^ 3) ≤ 1 / M := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ β0 M0, one_mul]
      refine le_trans ?_ b5
      have : 0 ≤ KT ^ 3 * M ^ 4 := by positivity
      nlinarith
    have d := mul_le_mul_of_nonneg_left b s0
    rw [measureReal_restrict_apply_univ]
    have : 2 / M = 1 / M + 1 / M := by ring
    linarith
  refine (ENNReal.ofReal_le_ofReal low).trans ((ofReal_int_le i1.integrableOn).trans ?_)
  rw [← lintegral_indicator mB]
  refine lintegral_mono fun s => ?_
  by_cases hs : s ∈ Bl n t M
  · have r := sub hs
    rw [Set.indicator_of_mem hs, Set.indicator_of_mem r]
    refine ENNReal.ofReal_le_ofReal ?_
    have f := (abs_le.1 (FF_near hnt hM β0 s r.1.1 ((two_links _).trans ((mul_le_mul_of_nonneg_left r.1.2 (sq_nonneg _)).trans n2))).1).1
    have := Real.add_one_le_exp (FF β ((√β)⁻¹ • Psi s))
    linarith
  · rw [Set.indicator_of_notMem hs]; exact zero_le

end Tor
end P4
