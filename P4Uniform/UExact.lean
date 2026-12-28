import P4Uniform.UChart

/-!
# The exact factor in front of the chart integral

For a gauge invariant function the integral over the orbits of an admissible set of transverse fields equals an integral over
the transverse fields themselves. Each orbit is met by exactly two gauge transformations, so there is a factor `2` on
the left. No error term appears.
-/

open Quaternion Finset MeasureTheory ENNReal

namespace P4.Tor
variable {n t : ℕ} [NeZero n] [NeZero t]

theorem neg_coe (U : SU2) : ((-1 * U * 1 : SU2) : ℍ[ℝ]) = -(U : ℍ[ℝ]) := by
  rw [mul_one, Metric.unitSphere.coe_mul]; exact neg_one_mul (U : ℍ[ℝ])

theorem neg_neg' (U : SU2) : -1 * (U * -1) * 1 = U := by
  apply Subtype.ext; rw [neg_coe, Metric.unitSphere.coe_mul]; change -((U : ℍ[ℝ]) * -1) = _; rw [mul_neg, mul_one, neg_neg]

/-- Density of Haar measure on imaginary parts. -/
noncomputable def dr (q : ℍ[ℝ]) : ℝ := jg 1 * (√(1 - ‖q‖ ^ 2))⁻¹

theorem jg_pos : 0 < jg 1 := by unfold jg; positivity

theorem dr_pos {q : ℍ[ℝ]} (h : ‖q‖ < 1) : 0 < dr q :=
  mul_pos jg_pos (inv_pos.2 (Real.sqrt_pos.2 (by nlinarith [norm_nonneg q])))

omit [NeZero n] [NeZero t] in
theorem dgi_dr {ι : Type*} (y : ι × Fin 3 → ℝ) (i : ι) (h : ‖cq y i‖ < 1) : dgi 1 (fun c => y (i, c)) = ENNReal.ofReal (dr (cq y i)) := by
  have e : ((1 : ℝ) • fun c => y (i, c)) = fun c => y (i, c) := one_smul _ _
  have n1 : nrm (fun c => y (i, c)) = ‖cq y i‖ := (norm_iq' _).symm
  unfold dgi di dr
  rw [e, n1, if_pos h, ← ENNReal.ofReal_mul jg_pos.le]

omit [NeZero n] [NeZero t] in
theorem dgi_zero {ι : Type*} (y : ι × Fin 3 → ℝ) (i : ι) (h : ¬ ‖cq y i‖ < 1) : dgi 1 (fun c => y (i, c)) = 0 := by
  have e : ((1 : ℝ) • fun c => y (i, c)) = fun c => y (i, c) := one_smul _ _
  have n1 : nrm (fun c => y (i, c)) = ‖cq y i‖ := (norm_iq' _).symm
  unfold dgi di
  rw [e, n1, if_neg h, mul_zero]

/-- Density of Haar measure in the chart. -/
noncomputable def Gd1 (p : V0 n t × Wt n t) : ℝ := |(fderiv ℝ (Pt (n := n) (t := t)) (Lam p)).det| * ∏ e, dr (cq (Pt (Lam p)) e)

/-- Image of the chart. -/
def Ou (δ : ℝ) (D : Set (Wt n t)) : Set (Lk n t → SU2) := {u | ∃ y ∈ Bd n t δ, ∃ a ∈ D, u = ug (QQ 1 y) (QQ 1 a.1)}

/-- Orbits of the transverse fields. -/
def Su (D : Set (Wt n t)) : Set (Lk n t → SU2) := {u | ∃ k : Tx n t → SU2, ∃ a ∈ D, ug k u = QQ 1 a.1}

omit [NeZero n] [NeZero t] in
theorem continuous_cq {ι : Type*} (i : ι) : Continuous fun y : ι × Fin 3 → ℝ => cq y i :=
  continuous_iq.comp (continuous_pi fun c => continuous_apply (i, c))

omit [NeZero n] [NeZero t] in
theorem isClosed_Bd (δ : ℝ) : IsClosed (Bd n t δ) := by
  have : Bd n t δ = ⋂ x, {y | ‖cq y x‖ ≤ δ} := by ext; simp [Bd]
  rw [this]
  exact isClosed_iInter fun x => isClosed_le (continuous_cq x).norm continuous_const

theorem Pt_Lam (p : V0 n t × Wt n t) (e : Lk n t) : cq (Pt (Lam p)) e = (wd p e).im := by
  have : cq (Pt (Lam p)) e = iq fun c => co c (wd p e) := by unfold cq Pt; rw [Lam.symm_apply_apply]
  rw [this]
  have : (fun c => co c (wd p e)) = fun c => co c (wd p e).im := by funext c; rw [co_im]
  rw [this, iq_co (by simp)]

section
variable {D : Set (Wt n t)} (hD : Dom D)
include hD

theorem im_lt {p : V0 n t × Wt n t} (h1 : p.1 ∈ Bd n t (1 / 8)) (h2 : p.2 ∈ D) (e : Lk n t) : ‖cq (Pt (Lam p)) e‖ < 1 := by
  obtain ⟨a, b⟩ := wd_near hD h1 h2 e
  rw [Pt_Lam]
  have := norm_sq_im (wd p e)
  rw [a] at this
  nlinarith [norm_nonneg (wd p e).im]

/-- The density is continuous. -/
theorem Gd1_cont : ContinuousOn (Gd1 (n := n) (t := t)) (Bd n t (1 / 8) ×ˢ D) := by
  intro p hp
  have c := Pt_cd hD hp.1 hp.2
  have c1 : ContinuousAt (fun p : V0 n t × Wt n t => fderiv ℝ (Pt (n := n) (t := t)) (Lam p)) p :=
    ContinuousAt.comp (f := fun p => Lam p) (g := fderiv ℝ Pt) (c.fderiv_right (m := 1) (by norm_num)).continuousAt Lam.continuous.continuousAt
  have c2 : ContinuousAt (fun p : V0 n t × Wt n t => Pt (Lam p)) p :=
    ContinuousAt.comp (f := fun p => Lam p) (g := Pt) c.continuousAt Lam.continuous.continuousAt
  refine ContinuousAt.continuousWithinAt ?_
  unfold Gd1
  refine ((ContinuousLinearMap.continuous_det.continuousAt.comp c1).abs).mul (tendsto_finsetProd _ fun e _ => ?_)
  have c3 : ContinuousAt (fun p : V0 n t × Wt n t => cq (Pt (Lam p)) e) p := (continuous_cq e).continuousAt.comp c2
  have pos : √(1 - ‖cq (Pt (Lam p)) e‖ ^ 2) ≠ 0 :=
    (Real.sqrt_pos.2 (by nlinarith [norm_nonneg (cq (Pt (Lam p)) e), im_lt hD hp.1 hp.2 e])).ne'
  exact continuousAt_const.mul ((Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub (c3.norm.pow 2))).inv₀ pos)

theorem Gd1_nonneg {p : V0 n t × Wt n t} (h1 : p.1 ∈ Bd n t (1 / 8)) (h2 : p.2 ∈ D) : 0 ≤ Gd1 p :=
  mul_nonneg (abs_nonneg _) (prod_nonneg fun e _ => (dr_pos (im_lt hD h1 h2 e)).le)

/-- Coordinates of a configuration. -/
noncomputable def crU (u : Lk n t → SU2) : V1 n t := fun q => co q.2 (u q.1)

omit hD [NeZero n] [NeZero t] in
theorem measurable_crU : Measurable (crU (n := n) (t := t)) := by
  refine measurable_pi_lambda _ fun q => ?_
  exact (coL q.2).continuous.measurable.comp (measurable_subtype_coe.comp (measurable_pi_apply q.1))

omit hD [NeZero n] [NeZero t] in
theorem QQ_crU {u : Lk n t → SU2} (h : ∀ e, 0 < (u e : ℍ[ℝ]).re) : QQ 1 (crU u) = u := by
  funext e; apply Subtype.ext
  have n1 : ‖(u e : ℍ[ℝ])‖ = 1 := norm_eq_of_mem_sphere _
  have x : cq (crU u) e = (u e : ℍ[ℝ]).im := by
    rw [← iq_co (q := (u e : ℍ[ℝ]).im) (by simp)]; exact congrArg iq (funext fun c => (co_im c (u e : ℍ[ℝ])).symm)
  rw [QQ_coe _ _ (by rw [x]; exact (im_norm_le _).trans n1.le), x]
  exact qs_of_unit n1 (h e).le

theorem crU_ug {p : V0 n t × Wt n t} (h1 : p.1 ∈ Bd n t (1 / 8)) (h2 : p.2 ∈ D) : crU (ug (QQ 1 p.1) (QQ 1 p.2.1)) = Pt (Lam p) := by
  funext q
  change co q.2 (ug (QQ 1 p.1) (QQ 1 p.2.1) q.1 : ℍ[ℝ]) = co q.2 (wd (Lam.symm (Lam p)) q.1)
  rw [Lam.symm_apply_apply, ug_wd p (fun x => (h1 x).trans (by norm_num)) fun e => (dom_sm hD h2 e).trans (by norm_num)]

variable {δ : ℝ} (hδ : δ ≤ 1 / 8)
include hδ

omit [NeZero n] [NeZero t] hD in
theorem Bd_mono : Bd n t δ ⊆ Bd n t (1 / 8) := fun _ h x => (h x).trans hδ

theorem Ou_eq : Ou δ D = {u | ∀ e, 0 < (u e : ℍ[ℝ]).re} ∩ crU ⁻¹' (Pt '' (Lam '' (Bd n t δ ×ˢ D))) := by
  ext u; constructor
  · rintro ⟨y, hy, a, ha, rfl⟩
    have hy' := Bd_mono hδ hy
    refine ⟨fun e => ?_, Lam (y, a), ⟨(y, a), ⟨hy, ha⟩, rfl⟩, (crU_ug hD (p := (y, a)) hy' ha).symm⟩
    rw [ug_wd (y, a) (fun x => (hy' x).trans (by norm_num)) fun e => (dom_sm hD ha e).trans (by norm_num)]
    linarith [(wd_near hD (p := (y, a)) hy' ha e).2]
  · rintro ⟨h, _, ⟨p, hp, rfl⟩, h2⟩
    refine ⟨p.1, hp.1, p.2, hp.2, ?_⟩
    have := crU_ug hD (Bd_mono hδ hp.1) hp.2
    rw [← QQ_crU h, ← h2, ← this, QQ_crU]
    intro e
    rw [ug_wd p (fun x => (Bd_mono hδ hp.1 x).trans (by norm_num)) fun e => (dom_sm hD hp.2 e).trans (by norm_num)]
    linarith [(wd_near hD (Bd_mono hδ hp.1) hp.2 e).2]

theorem region_meas : MeasurableSet (Lam '' (Bd n t δ ×ˢ D)) :=
  Lam.toHomeomorph.measurableEmbedding.measurableSet_image.2 ((isClosed_Bd δ).measurableSet.prod hD.cpt.isClosed.measurableSet)

theorem Pt_inj : Set.InjOn (Pt (n := n) (t := t)) (Lam '' (Bd n t δ ×ˢ D)) := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h
  rw [← crU_ug hD (Bd_mono hδ hp.1) hp.2, ← crU_ug hD (Bd_mono hδ hq.1) hq.2] at h
  have pos : ∀ {p : V0 n t × Wt n t}, p ∈ Bd n t δ ×ˢ D → ∀ e, 0 < (ug (QQ 1 p.1) (QQ 1 p.2.1) e : ℍ[ℝ]).re := fun {p} hp e => by
    rw [ug_wd p (fun x => (Bd_mono hδ hp.1 x).trans (by norm_num)) fun e => (dom_sm hD hp.2 e).trans (by norm_num)]
    linarith [(wd_near hD (Bd_mono hδ hp.1) hp.2 e).2]
  have h' := congrArg (QQ 1) h
  rw [QQ_crU (pos hp), QQ_crU (pos hq)] at h'
  rw [chart_inj hD hδ hp.1 hp.2 hq.1 hq.2 h']

theorem Pt_fd : ∀ ζ ∈ Lam '' (Bd n t δ ×ˢ D), HasFDerivWithinAt (Pt (n := n) (t := t)) (fderiv ℝ Pt ζ) (Lam '' (Bd n t δ ×ˢ D)) ζ := by
  rintro _ ⟨p, hp, rfl⟩
  exact ((Pt_cd hD (Bd_mono hδ hp.1) hp.2).differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt

theorem Ou_meas : MeasurableSet (Ou δ D) := by
  rw [Ou_eq hD hδ]
  refine MeasurableSet.inter ?_ (measurable_crU (measurable_image_of_fderivWithin (region_meas hD hδ) (Pt_fd hD hδ) (Pt_inj hD hδ)))
  have : {u : Lk n t → SU2 | ∀ e, 0 < (u e : ℍ[ℝ]).re} = ⋂ e, {u | 0 < (u e : ℍ[ℝ]).re} := by ext; simp
  rw [this]
  exact MeasurableSet.iInter fun e =>
    (continuous_re.measurable.comp (measurable_subtype_coe.comp (measurable_pi_apply e))) measurableSet_Ioi

variable (ν : Measure SU2) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
variable {μ : Measure (Wt n t)} [μ.IsAddHaarMeasure] (hμ : MeasurePreserving (Lam (n := n) (t := t)) ((volume : Measure (V0 n t)).prod μ) volume)
include hμ

/-- Integral over the image of the chart. -/
theorem Ou_int {F : (Lk n t → SU2) → ℝ≥0∞} (mF : Measurable F) (iF : ∀ h u, F (ug h u) = F u) :
    ∫⁻ u in Ou δ D, F u ∂hp ν (Lk n t)
      = ∫⁻ y in Bd n t δ, ∫⁻ a in D, ENNReal.ofReal (Gd1 (y, a)) * F (QQ 1 a.1) ∂μ := by
  have mO := Ou_meas hD hδ
  have mR := region_meas hD hδ
  have mI := measurable_image_of_fderivWithin mR (Pt_fd hD hδ) (Pt_inj hD hδ)
  have mDd : MeasurableSet (Bd n t δ ×ˢ D) := (isClosed_Bd δ).measurableSet.prod hD.cpt.isClosed.measurableSet
  have Oe := Ou_eq hD hδ
  rw [← lintegral_indicator mO, haar_pi_im ν one_pos (mF.indicator mO) fun u hu =>
    Set.indicator_of_notMem (fun h => by obtain ⟨i, hi⟩ := hu; rw [Oe] at h; exact absurd (h.1 i) (not_lt.2 hi)) _]
  have e : ∀ x : V1 n t, (∏ i, dgi 1 fun c => x (i, c)) * (Ou δ D).indicator F (QQ 1 x)
      = (Pt '' (Lam '' (Bd n t δ ×ˢ D))).indicator (fun x => (∏ i, dgi 1 fun c => x (i, c)) * F (QQ 1 x)) x := fun x => by
    by_cases n1 : ∀ i, ‖cq x i‖ < 1
    · have cr : crU (QQ 1 x) = x := by
        funext ⟨i, c⟩
        change co c (QQ 1 x i : ℍ[ℝ]) = _
        rw [QQ_coe _ _ (n1 i).le, ← co_im, qs_im (cq_re _ _)]; exact co_iq _ _
      have ps : ∀ i, 0 < (QQ 1 x i : ℍ[ℝ]).re := fun i => by
        rw [QQ_coe _ _ (n1 i).le, qs_re (cq_re _ _)]
        exact Real.sqrt_pos.2 (by nlinarith [norm_nonneg (cq x i), n1 i])
      by_cases hx : x ∈ Pt '' (Lam '' (Bd n t δ ×ˢ D))
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (by rw [Oe]; exact ⟨ps, by
          change crU (QQ 1 x) ∈ Pt '' (Lam '' (Bd n t δ ×ˢ D)); rwa [cr]⟩)]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem, mul_zero]
        rw [Oe]; rintro ⟨-, h2⟩
        change crU (QQ 1 x) ∈ Pt '' (Lam '' (Bd n t δ ×ˢ D)) at h2
        rw [cr] at h2; exact hx h2
    · obtain ⟨i, hi⟩ := not_forall.1 n1
      have z : (∏ i, dgi 1 fun c => x (i, c)) = 0 := prod_eq_zero (mem_univ i) (dgi_zero x i hi)
      rw [z, zero_mul]
      by_cases hx : x ∈ Pt '' (Lam '' (Bd n t δ ×ˢ D))
      · rw [Set.indicator_of_mem hx, z, zero_mul]
      · rw [Set.indicator_of_notMem hx]
  simp only [e]
  rw [lintegral_indicator mI, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume mR (Pt_fd hD hδ) (Pt_inj hD hδ)]
  have me : MeasurableEmbedding (Lam (n := n) (t := t)) := Lam.toHomeomorph.measurableEmbedding
  rw [← hμ.setLIntegral_comp_emb me]
  have st : ∀ p ∈ Bd n t δ ×ˢ D, ENNReal.ofReal |(fderiv ℝ (Pt (n := n) (t := t)) (Lam p)).det| *
      ((∏ i, dgi 1 fun c => Pt (Lam p) (i, c)) * F (QQ 1 (Pt (Lam p)))) = ENNReal.ofReal (Gd1 p) * F (QQ 1 p.2.1) := fun p hp => by
    have h1 := Bd_mono hδ hp.1
    have q1 : (∏ i, dgi 1 fun c => Pt (Lam p) (i, c)) = ENNReal.ofReal (∏ e, dr (cq (Pt (Lam p)) e)) := by
      rw [ENNReal.ofReal_prod_of_nonneg fun e _ => (dr_pos (im_lt hD h1 hp.2 e)).le]
      exact prod_congr rfl fun e _ => dgi_dr _ _ (im_lt hD h1 hp.2 e)
    have q2 : F (QQ 1 (Pt (Lam p))) = F (QQ 1 p.2.1) := by
      rw [← crU_ug hD h1 hp.2, QQ_crU, iF]
      intro e
      rw [ug_wd p (fun x => (h1 x).trans (by norm_num)) fun e => (dom_sm hD hp.2 e).trans (by norm_num)]
      linarith [(wd_near hD h1 hp.2 e).2]
    rw [q1, q2, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _)]; rfl
  rw [setLIntegral_congr_fun mDd st, ← Measure.prod_restrict]
  refine lintegral_prod _ ?_
  have cG : AEMeasurable (Gd1 (n := n) (t := t)) (((volume : Measure (V0 n t)).prod μ).restrict (Bd n t δ ×ˢ D)) :=
    ((Gd1_cont hD).mono (Set.prod_mono (Bd_mono hδ) le_rfl)).aemeasurable mDd
  rw [Measure.prod_restrict]
  exact cG.ennreal_ofReal.mul (mF.comp ((measurable_QQ 1).comp (measurable_subtype_coe.comp measurable_snd))).aemeasurable

omit hD hμ [μ.IsAddHaarMeasure] in
/-- Haar measure of small gauge transformations. -/
theorem small_gauge : hp ν (Tx n t) {k | ∀ x, 0 < (k x : ℍ[ℝ]).re ∧ ‖(k x : ℍ[ℝ]).im‖ ≤ δ}
    = ∫⁻ y in Bd n t δ, ENNReal.ofReal (∏ x, dr (cq y x)) := by
  obtain ⟨B, hB⟩ : ∃ B : Set (Tx n t → SU2), B = {k | ∀ x, 0 < (k x : ℍ[ℝ]).re ∧ ‖(k x : ℍ[ℝ]).im‖ ≤ δ} := ⟨_, rfl⟩
  have mB : MeasurableSet B := by
    have : B = ⋂ x, {k | 0 < (k x : ℍ[ℝ]).re ∧ ‖(k x : ℍ[ℝ]).im‖ ≤ δ} := by rw [hB]; ext; simp
    rw [this]
    have mk : ∀ x, Measurable fun k : Tx n t → SU2 => (k x : ℍ[ℝ]) := fun x => measurable_subtype_coe.comp (measurable_pi_apply x)
    refine MeasurableSet.iInter fun x => MeasurableSet.inter ((continuous_re.measurable.comp (mk x)) measurableSet_Ioi) ?_
    exact (Quaternion.continuous_im.norm.measurable.comp (mk x)) measurableSet_Iic
  rw [← hB, ← lintegral_indicator_one mB, haar_pi_im ν one_pos (measurable_one.indicator mB) fun u hu =>
    Set.indicator_of_notMem (fun h => by obtain ⟨i, hi⟩ := hu; rw [hB] at h; exact absurd (h i).1 (not_lt.2 hi)) _,
    ← lintegral_indicator (isClosed_Bd δ).measurableSet]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ Bd n t δ
  · have l1 : ∀ x, ‖cq y x‖ < 1 := fun x => lt_of_le_of_lt (hy x) (by linarith)
    rw [Set.indicator_of_mem hy, Set.indicator_of_mem, ENNReal.ofReal_prod_of_nonneg fun e _ => (dr_pos (l1 e)).le]
    · simp only [Pi.one_apply, mul_one]
      exact prod_congr rfl fun e _ => dgi_dr _ _ (l1 e)
    · rw [hB]; intro x
      exact ⟨T_re hδ hy x, by rw [QQ_coe _ _ (l1 x).le, qs_im (cq_re _ _)]; exact hy x⟩
  · rw [Set.indicator_of_notMem hy]
    by_cases l1 : ∀ x, ‖cq y x‖ < 1
    · rw [Set.indicator_of_notMem, mul_zero]
      rw [hB]; intro h
      refine hy fun x => ?_
      have := (h x).2
      rwa [QQ_coe _ _ (l1 x).le, qs_im (cq_re _ _)] at this
    · obtain ⟨i, hi⟩ := not_forall.1 l1
      rw [prod_eq_zero (mem_univ i) (dgi_zero y i hi), zero_mul]

omit hμ [μ.IsAddHaarMeasure] in
/-- **Multiplicity two.** Every orbit is met by the small gauge transformations and their negatives, and by no others. -/
theorem ou_two {u : Lk n t → SU2} (hu : u ∈ Su D) :
    ou ν (Ou δ D) u = 2 * ∫⁻ y in Bd n t δ, ENNReal.ofReal (∏ x, dr (cq y x)) := by
  haveI := haar_right ν
  have mO := Ou_meas hD hδ
  obtain ⟨k0, a, ha, e0⟩ := hu
  rw [← ou_inv ν mO k0 u, e0, ← small_gauge hδ ν]
  obtain ⟨B, hB⟩ : ∃ B : Set (Tx n t → SU2), B = {k | ∀ x, 0 < (k x : ℍ[ℝ]).re ∧ ‖(k x : ℍ[ℝ]).im‖ ≤ δ} := ⟨_, rfl⟩
  have mB : MeasurableSet B := by
    have : B = ⋂ x, {k | 0 < (k x : ℍ[ℝ]).re ∧ ‖(k x : ℍ[ℝ]).im‖ ≤ δ} := by rw [hB]; ext; simp
    rw [this]
    have mk : ∀ x, Measurable fun k : Tx n t → SU2 => (k x : ℍ[ℝ]) := fun x => measurable_subtype_coe.comp (measurable_pi_apply x)
    refine MeasurableSet.iInter fun x => MeasurableSet.inter ((continuous_re.measurable.comp (mk x)) measurableSet_Ioi) ?_
    exact (Quaternion.continuous_im.norm.measurable.comp (mk x)) measurableSet_Iic
  rw [← hB]
  have Bi : ∀ k, k ∈ B ↔ ∃ y ∈ Bd n t δ, k = QQ 1 y := fun k => by
    rw [hB]; constructor
    · intro h
      obtain ⟨y, hy⟩ : ∃ y : V0 n t, y = fun p => co p.2 (k p.1 : ℍ[ℝ]) := ⟨_, rfl⟩
      have c1 : ∀ x, cq y x = (k x : ℍ[ℝ]).im := fun x => by
        rw [← iq_co (q := (k x : ℍ[ℝ]).im) (by simp), hy]; exact congrArg iq (funext fun c => (co_im c (k x : ℍ[ℝ])).symm)
      refine ⟨y, fun x => by rw [c1]; exact (h x).2, ?_⟩
      funext x; apply Subtype.ext
      rw [QQ_coe _ _ (by rw [c1]; exact (h x).2.trans (by linarith)), c1]
      exact (qs_of_unit (norm_eq_of_mem_sphere _) (h x).1.le).symm
    · rintro ⟨y, hy, rfl⟩ x
      exact ⟨T_re hδ hy x, by rw [QQ_coe _ _ ((hy x).trans (by linarith)), qs_im (cq_re _ _)]; exact hy x⟩
  have neg_ug : ∀ (k : Tx n t → SU2) u, ug (fun x => -1 * k x * 1) u = ug k u := fun k u => by
    funext e; apply Subtype.ext
    have q1 : ∀ x, qf (fun x => -1 * k x * 1) x = -(qf k x) := fun x => neg_coe (k x)
    rw [ug_coe, ug_coe, Ts_ap, Ts_ap, q1, neg_coe]
    simp only [mul_neg, neg_mul, star_neg, neg_neg]
  have key : ∀ k, (Ou δ D).indicator (1 : (Lk n t → SU2) → ℝ≥0∞) (ug k (QQ 1 a.1))
      = B.indicator 1 k + B.indicator 1 (fun x => -1 * k x * 1) := fun k => by
    have ne : k ∈ B → (fun x => -1 * k x * 1) ∈ B → False := fun h h' => by
      rw [hB] at h h'
      have h2 := (h' 0).1
      have : ((-1 * k 0 * 1 : SU2) : ℍ[ℝ]) = -(k 0 : ℍ[ℝ]) := neg_coe _
      rw [this, Quaternion.re_neg] at h2
      linarith [(h 0).1]
    by_cases hk : ug k (QQ 1 a.1) ∈ Ou δ D
    · rw [Set.indicator_of_mem hk]
      obtain ⟨y, hy, b, hb, e⟩ := hk
      have e' : ug (fun x => (QQ 1 y x)⁻¹ * k x) (QQ 1 a.1) = QQ 1 b.1 := by
        rw [← ug_ug (fun x => (QQ 1 y x)⁻¹), e, ug_ug]
        simp only [inv_mul_cancel]; exact ug_one _
      rcases two_reps hD ha hb e' with q | q
      · have h1 : k ∈ B := (Bi k).2 ⟨y, hy, by funext x; exact (inv_mul_eq_one.1 (q x)).symm⟩
        rw [Set.indicator_of_mem h1, Set.indicator_of_notMem (ne h1)]; simp
      · have h1 : (fun x => -1 * k x * 1) ∈ B := (Bi _).2 ⟨y, hy, by
          funext x
          have := inv_mul_eq_iff_eq_mul.1 (q x)
          rw [this]; exact neg_neg' _⟩
        rw [Set.indicator_of_mem h1, Set.indicator_of_notMem fun h => ne h h1]; simp
    · rw [Set.indicator_of_notMem hk]
      have h1 : k ∉ B := fun h => by
        obtain ⟨y, hy, e⟩ := (Bi k).1 h
        exact hk ⟨y, hy, a, ha, by rw [e]⟩
      have h2 : (fun x => -1 * k x * 1) ∉ B := fun h => by
        obtain ⟨y, hy, e⟩ := (Bi _).1 h
        exact hk ⟨y, hy, a, ha, by rw [← e, neg_ug]⟩
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, add_zero]
  unfold ou
  simp only [key]
  rw [lintegral_add_left (measurable_one.indicator mB),
    (mp_pi ν (fun _ : Tx n t => (-1 : SU2)) fun _ => 1).lintegral_comp (f := fun k => B.indicator 1 k) (measurable_one.indicator mB),
    lintegral_indicator_one mB, two_mul]

omit hμ [μ.IsAddHaarMeasure] hδ ν [ν.IsHaarMeasure] [IsProbabilityMeasure ν] in
theorem ou_none (ν : Measure SU2) {u : Lk n t → SU2} (hu : u ∉ Su D) : ou ν (Ou δ D) u = 0 := by
  unfold ou
  have : ∀ k, (Ou δ D).indicator (1 : (Lk n t → SU2) → ℝ≥0∞) (ug k u) = 0 := fun k => by
    refine Set.indicator_of_notMem ?_ _
    rintro ⟨y, hy, a, ha, e⟩
    refine hu ⟨fun x => (QQ 1 y x)⁻¹ * k x, a, ha, ?_⟩
    rw [← ug_ug (fun x => (QQ 1 y x)⁻¹), e, ug_ug]
    simp only [inv_mul_cancel]; exact ug_one _
  simp [this]

end

end P4.Tor
