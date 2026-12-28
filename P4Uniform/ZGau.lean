import P4Uniform.ZWhite

/-!
# The Gaussian on the transverse fields in whitened coordinates
-/

open Quaternion Finset MeasureTheory ENNReal

namespace P4.Tor
variable {n t : ℕ} [NeZero n] [NeZero t]

/-- The reference Gaussian in whitened coordinates. -/
noncomputable abbrev nuT (n t : ℕ) [NeZero n] [NeZero t] : Measure (X3 n t) := nu3 m0 (k1 n t)

theorem m0_pos : ∀ j, 0 < m0 j := fun _ => one_pos
theorem k1_pos : ∀ j, 0 < k1 n t j := fun _ => one_pos

instance : IsProbabilityMeasure (nuT n t) :=
  (marginals (μ := fun p : Empty × Fin 3 => m0 p.1) (κ := fun p : Fin (Nm n t) × Fin 3 => k1 n t p.1) (fun p => m0_pos p.1) fun p => k1_pos p.1).1

theorem Kn_smul (r : ℝ) (a : Wt n t) : Kn (fa (r • a)) = r ^ 2 * Kn (fa a) := by
  unfold Kn
  rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]; refine sum_congr rfl fun j _ => ?_
  have : fa (r • a) j = r • fa a j := (f1 (n := n) (t := t) j).map_smul r a.1
  rw [this, map_smul, ← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

theorem Kn_nonneg (a : Wt n t) : 0 ≤ Kn (fa a) := by unfold Kn; positivity

theorem nuW_eq (s : X3 n t) : nuW (fun p : Empty × Fin 3 => m0 p.1) (fun p : Fin (Nm n t) × Fin 3 => k1 n t p.1) s = Real.exp (-Kn (fa (Psi s)) / 2) := by
  unfold nuW OmP
  rw [Nsq_all]; simp [Psi_ap]

/-- Gaussian weight of the transverse fields. -/
noncomputable def wg (β : ℝ) (a : Wt n t) : ℝ := Real.exp (-(β * Kn (fa a)) / 2)

theorem wg_meas (β : ℝ) : Measurable (wg (n := n) (t := t) β) := by
  unfold wg; exact ((continuous_const.mul continuous_Kn).neg.div_const 2).rexp.measurable

/-- Gaussian normalization. -/
noncomputable def ZW (μ : Measure (Wt n t)) (β : ℝ) : ℝ≥0∞ := ∫⁻ a, ENNReal.ofReal (wg β a) ∂μ

theorem gauss_aux (μ : Measure (Wt n t)) [μ.IsAddHaarMeasure] {β : ℝ} (hβ : 0 < β) : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧
    ∀ G : Wt n t → ℝ≥0∞, Measurable G → ∫⁻ a, G a * ENNReal.ofReal (wg β a) ∂μ = c * ∫⁻ s, G ((√β)⁻¹ • Psi s) ∂nuT n t := by
  have r0 : (√β)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hβ).ne'
  obtain ⟨L, hL⟩ : ∃ L : X3 n t ≃L[ℝ] Wt n t, ∀ s, L s = (√β)⁻¹ • Psi s :=
    ⟨Psi.trans (ContinuousLinearEquiv.smulLeft (Units.mk0 _ r0)), fun s => rfl⟩
  haveI : (Measure.map L (volume : Measure (X3 n t))).IsAddHaarMeasure := L.isAddHaarMeasure_map volume
  obtain ⟨c, hc⟩ : ∃ c : NNReal, c = Measure.addHaarScalarFactor μ (Measure.map L volume) := ⟨_, rfl⟩
  have e : μ = c • Measure.map L volume := by rw [hc]; exact Measure.isAddLeftInvariant_eq_smul _ _
  have c0 : c ≠ 0 := by rw [hc]; exact (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne'
  obtain ⟨I, hI⟩ : ∃ I, I = ∫⁻ s : X3 n t, ENNReal.ofReal (nuW (fun p : Empty × Fin 3 => m0 p.1) (fun p : Fin (Nm n t) × Fin 3 => k1 n t p.1) s) := ⟨_, rfl⟩
  have en : nuT n t = I⁻¹ • volume.withDensity fun s => ENNReal.ofReal (nuW (fun p : Empty × Fin 3 => m0 p.1) (fun p : Fin (Nm n t) × Fin 3 => k1 n t p.1) s) := by
    rw [hI]; rfl
  have mW : Measurable fun s : X3 n t => ENNReal.ofReal (nuW (fun p : Empty × Fin 3 => m0 p.1) (fun p : Fin (Nm n t) × Fin 3 => k1 n t p.1) s) :=
    (measurable_nuW _ _).ennreal_ofReal
  have P : nuT n t Set.univ = 1 := measure_univ
  rw [en, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← hI, smul_eq_mul] at P
  have I0 : I ≠ 0 := fun h => by rw [h, mul_zero] at P; exact zero_ne_one P
  have It : I ≠ ⊤ := fun h => by rw [h] at P; simp at P
  refine ⟨c * I, mul_ne_zero (by exact_mod_cast c0) I0, ENNReal.mul_ne_top ENNReal.coe_ne_top It, fun G mG => ?_⟩
  have mL : Measurable L := L.continuous.measurable
  have R : ∫⁻ s, G ((√β)⁻¹ • Psi s) ∂nuT n t = I⁻¹ * ∫⁻ s, ENNReal.ofReal (nuW (fun p : Empty × Fin 3 => m0 p.1) (fun p : Fin (Nm n t) × Fin 3 => k1 n t p.1) s) * G (L s) := by
    simp only [← hL]
    rw [en, lintegral_smul_measure, smul_eq_mul]
    congr 1
    exact lintegral_withDensity_eq_lintegral_mul volume mW (mG.comp mL)
  rw [e, lintegral_smul_measure, lintegral_map (f := fun a => G a * ENNReal.ofReal (wg β a)) (mG.mul (wg_meas β).ennreal_ofReal) mL, R,
    mul_assoc, ← mul_assoc I, ENNReal.mul_inv_cancel I0 It, one_mul]
  change (c : ℝ≥0∞) * _ = _
  congr 1
  refine lintegral_congr fun s => ?_
  rw [mul_comm, nuW_eq, hL]
  congr 2
  unfold wg
  rw [Kn_smul, inv_pow, Real.sq_sqrt hβ.le, ← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul]

/-- **The Gaussian integral over the transverse fields in whitened coordinates.** -/
theorem gauss_W (μ : Measure (Wt n t)) [μ.IsAddHaarMeasure] {β : ℝ} (hβ : 0 < β) {G : Wt n t → ℝ≥0∞} (mG : Measurable G) :
    ∫⁻ a, G a * ENNReal.ofReal (wg β a) ∂μ = ZW μ β * ∫⁻ s, G ((√β)⁻¹ • Psi s) ∂nuT n t := by
  obtain ⟨c, -, -, h⟩ := gauss_aux μ hβ
  rw [h G mG]; congr 1
  have := h (fun _ => 1) measurable_const
  simp only [one_mul, lintegral_const, measure_univ, mul_one] at this
  exact this.symm

theorem ZW_ne (μ : Measure (Wt n t)) [μ.IsAddHaarMeasure] {β : ℝ} (hβ : 0 < β) : ZW μ β ≠ 0 ∧ ZW μ β ≠ ⊤ := by
  obtain ⟨c, c0, ct, h⟩ := gauss_aux μ hβ
  have := h (fun _ => 1) measurable_const
  simp only [one_mul, lintegral_const, measure_univ, mul_one] at this
  unfold ZW; rw [this]; exact ⟨c0, ct⟩

end P4.Tor
