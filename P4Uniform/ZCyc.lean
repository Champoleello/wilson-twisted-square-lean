import P4Uniform.ZTrc

/-!
# Cyclic products of kernels
-/

open MeasureTheory Finset ENNReal

namespace P4
set_option linter.unusedSectionVars false
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (K : CK X)

theorem kp_meas (m : ℕ) : Measurable fun p : X × X => ENNReal.ofReal (kp μ K m p.1 p.2) := (kp_cont μ K m).measurable.ennreal_ofReal

theorem kp_succ (m : ℕ) (x y : X) : ENNReal.ofReal (kp μ K (m + 1) x y) = ∫⁻ z, ENNReal.ofReal (K.k x z) * ENNReal.ofReal (kp μ K m z y) ∂μ := by
  have c : Continuous fun z => K.k x z * kp μ K m z y := (K.cont_right x).mul (kp_col μ K m y)
  change ENNReal.ofReal (∫ z, K.k x z * kp μ K m z y ∂μ) = _
  rw [ofReal_integral_eq_lintegral_ofReal (int_c μ c) (.of_forall fun z => mul_nonneg (K.pos _ _).le (kp_pos μ K m z y))]
  exact lintegral_congr fun z => ENNReal.ofReal_mul (K.pos _ _).le

theorem k_meas {Y : Type*} [MeasurableSpace Y] {f g : Y → X} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun w => ENNReal.ofReal (K.k (f w) (g w)) := (K.cont.measurable.ennreal_ofReal).comp (hf.prodMk hg)

theorem peel (m : ℕ) {G : (Fin (m + 1) → X) → ℝ≥0∞} (mG : Measurable G) :
    ∫⁻ V, G V ∂Measure.pi (fun _ => μ) = ∫⁻ z, ∫⁻ W : Fin m → X, G (Fin.cons z W) ∂Measure.pi (fun _ => μ) ∂μ := by
  have mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) 0).symm
  have h := lintegral_prod (μ := μ) (ν := Measure.pi fun _ : Fin m => μ) _ (mG.comp mp.measurable).aemeasurable
  have h2 := mp.lintegral_comp mG
  rw [← h2]
  refine h.trans (lintegral_congr fun z => lintegral_congr fun W => ?_)
  change G _ = _
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

/-- Open chains. -/
theorem chain (m : ℕ) (x : X) {F : X → ℝ≥0∞} (mF : Measurable F) :
    ∫⁻ W : Fin (m + 1) → X, ENNReal.ofReal (K.k x (W 0)) * (∏ i : Fin m, ENNReal.ofReal (K.k (W i.castSucc) (W i.succ))) * F (W (Fin.last m)) ∂Measure.pi (fun _ => μ)
      = ∫⁻ y, ENNReal.ofReal (kp μ K m x y) * F y ∂μ := by
  have mk : Measurable fun p : X × X => ENNReal.ofReal (K.k p.1 p.2) := K.cont.measurable.ennreal_ofReal
  induction m generalizing x with
  | zero =>
    have mp := measurePreserving_funUnique μ (Fin 1)
    have mg : Measurable fun y => ENNReal.ofReal (kp μ K 0 x y) * F y := ((kp_meas μ K 0).comp measurable_prodMk_left).mul mF
    rw [← mp.lintegral_comp mg]
    refine lintegral_congr fun W => ?_
    simp [kp]
  | succ m ih =>
    have mG : Measurable fun W : Fin (m + 2) → X => ENNReal.ofReal (K.k x (W 0)) * (∏ i : Fin (m + 1), ENNReal.ofReal (K.k (W i.castSucc) (W i.succ))) * F (W (Fin.last (m + 1))) :=
      ((k_meas K measurable_const (measurable_pi_apply 0)).mul (Finset.measurable_prod _ fun i _ => k_meas K (measurable_pi_apply _) (measurable_pi_apply _))).mul
        (mF.comp (measurable_pi_apply (Fin.last (m + 1))))
    rw [peel μ _ mG]
    simp only [Fin.cons_zero, Fin.prod_univ_succ (n := m), Fin.castSucc_zero, Fin.cons_succ, ← Fin.succ_castSucc, ← Fin.succ_last]
    have st : ∀ z, ∫⁻ W : Fin (m + 1) → X, ENNReal.ofReal (K.k x z) * (ENNReal.ofReal (K.k z (W 0)) * ∏ i : Fin m, ENNReal.ofReal (K.k (W i.castSucc) (W i.succ))) * F (W (Fin.last m)) ∂Measure.pi (fun _ => μ)
        = ∫⁻ y, ENNReal.ofReal (K.k x z) * (ENNReal.ofReal (kp μ K m z y) * F y) ∂μ := fun z => by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← ih z, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_congr fun W => by ring
    refine (lintegral_congr st).trans ?_
    have mj : Measurable fun p : X × X => ENNReal.ofReal (K.k x p.1) * (ENNReal.ofReal (kp μ K m p.1 p.2) * F p.2) :=
      (mk.comp (measurable_const.prodMk measurable_fst)).mul ((kp_meas μ K m).mul (mF.comp measurable_snd))
    rw [lintegral_lintegral_swap mj.aemeasurable]
    refine lintegral_congr fun y => ?_
    have h := lintegral_mul_const (μ := μ) (f := fun z => ENNReal.ofReal (K.k x z) * ENNReal.ofReal (kp μ K m z y)) (F y)
      ((k_meas K measurable_const measurable_id).mul ((kp_meas μ K m).comp measurable_prodMk_right))
    rw [kp_succ, ← h]
    exact lintegral_congr fun z => by ring

/-- **Closed chains.** -/
theorem closed_chain (m : ℕ) : ∫⁻ V : Fin (m + 2) → X, ∏ i, ENNReal.ofReal (K.k (V i) (V (i + 1))) ∂Measure.pi (fun _ => μ)
    = ENNReal.ofReal (∫ x, ∫ y, kp μ K m x y * K.k y x ∂μ ∂μ) := by
  have mk : Measurable fun p : X × X => ENNReal.ofReal (K.k p.1 p.2) := K.cont.measurable.ennreal_ofReal
  have mG : Measurable fun V : Fin (m + 2) → X => ∏ i, ENNReal.ofReal (K.k (V i) (V (i + 1))) :=
    Finset.measurable_prod _ fun i _ => k_meas K (measurable_pi_apply _) (measurable_pi_apply _)
  rw [peel μ _ mG]
  have p : ∀ (x : X) (W : Fin (m + 1) → X), ∏ i : Fin (m + 2), ENNReal.ofReal (K.k ((Fin.cons x W : Fin (m + 2) → X) i) ((Fin.cons x W : Fin (m + 2) → X) (i + 1)))
      = ENNReal.ofReal (K.k x (W 0)) * (∏ i : Fin m, ENNReal.ofReal (K.k (W i.castSucc) (W i.succ))) * ENNReal.ofReal (K.k (W (Fin.last m)) x) := fun x W => by
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_succ]
    congr 1
    · congr 1
      · refine prod_congr rfl fun i _ => ?_
        have : (i.succ.castSucc + 1 : Fin (m + 2)) = i.succ.succ := by rw [Fin.coeSucc_eq_succ]
        rw [this, ← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]
    · rw [Fin.last_add_one, Fin.cons_zero, ← Fin.succ_last, Fin.cons_succ]
  simp only [p]
  have c1 : ∀ x, Continuous fun y => kp μ K m x y * K.k y x := fun x => (kp_row μ K m x).mul (K.cont.comp (Continuous.prodMk_left x))
  have c2 : Continuous fun x => ∫ y, kp μ K m x y * K.k y x ∂μ := by
    have := continuous_parametric_integral_of_continuous (μ := μ) (f := fun (x : X) (y : X) => kp μ K m x y * K.k y x)
      ((kp_cont μ K m).mul (K.cont.comp continuous_swap)) isCompact_univ
    simpa only [Measure.restrict_univ] using this
  rw [ofReal_integral_eq_lintegral_ofReal (int_c μ c2) (.of_forall fun x => integral_nonneg fun y => mul_nonneg (kp_pos μ K m x y) (K.pos _ _).le)]
  refine lintegral_congr fun x => ?_
  rw [chain μ K m x (F := fun y => ENNReal.ofReal (K.k y x)) (k_meas K measurable_id measurable_const),
    ofReal_integral_eq_lintegral_ofReal (int_c μ (c1 x)) (.of_forall fun y => mul_nonneg (kp_pos μ K m x y) (K.pos _ _).le)]
  exact lintegral_congr fun y => (ENNReal.ofReal_mul (kp_pos μ K m x y)).symm

/-- A bound for closed chains from a bound for the rows. -/
theorem closed_le {ρ : ℝ≥0∞} (h : ∀ x, ∫⁻ y, ENNReal.ofReal (K.k x y) ∂μ ≤ ρ) (h1 : ∀ x y, K.k x y ≤ 1) (m : ℕ) :
    ENNReal.ofReal (∫ x, ∫ y, kp μ K m x y * K.k y x ∂μ ∂μ) ≤ ρ ^ (m + 1) := by
  have mk : Measurable fun p : X × X => ENNReal.ofReal (K.k p.1 p.2) := K.cont.measurable.ennreal_ofReal
  have r : ∀ m x, ∫⁻ y, ENNReal.ofReal (kp μ K m x y) ∂μ ≤ ρ ^ (m + 1) := fun m => by
    induction m with
    | zero => intro x; simpa [kp] using h x
    | succ m ih =>
      intro x
      simp only [kp_succ]
      rw [lintegral_lintegral_swap ((mk.comp (measurable_const.prodMk measurable_snd)).mul ((kp_meas μ K m).comp measurable_swap)).aemeasurable]
      calc _ ≤ ∫⁻ z, ENNReal.ofReal (K.k x z) * ρ ^ (m + 1) ∂μ := lintegral_mono fun z => by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; exact mul_le_mul_right (ih z) _
        _ = (∫⁻ z, ENNReal.ofReal (K.k x z) ∂μ) * ρ ^ (m + 1) := lintegral_mul_const _ (mk.comp measurable_prodMk_left)
        _ ≤ ρ * ρ ^ (m + 1) := mul_le_mul_left (h x) _
        _ = _ := by ring
  rw [← closed_chain]
  have c1 : ∀ x, Continuous fun y => kp μ K m x y * K.k y x := fun x => (kp_row μ K m x).mul (K.cont.comp (Continuous.prodMk_left x))
  have c2 : Continuous fun x => ∫ y, kp μ K m x y * K.k y x ∂μ := by
    have := continuous_parametric_integral_of_continuous (μ := μ) (f := fun (x : X) (y : X) => kp μ K m x y * K.k y x)
      ((kp_cont μ K m).mul (K.cont.comp continuous_swap)) isCompact_univ
    simpa only [Measure.restrict_univ] using this
  rw [closed_chain, ofReal_integral_eq_lintegral_ofReal (int_c μ c2) (.of_forall fun x => integral_nonneg fun y => mul_nonneg (kp_pos μ K m x y) (K.pos _ _).le)]
  calc _ ≤ ∫⁻ _x, ρ ^ (m + 1) ∂μ := lintegral_mono fun x => by
        rw [ofReal_integral_eq_lintegral_ofReal (int_c μ (c1 x)) (.of_forall fun y => mul_nonneg (kp_pos μ K m x y) (K.pos _ _).le)]
        exact (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (kp_pos μ K m x y) (h1 y x))).trans (r m x)
    _ = _ := by simp

end P4
