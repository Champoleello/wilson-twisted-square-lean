import P4Uniform.UExact

/-!
# The gauge fixed integral with its exact factor

Shrinking the gauge directions in the chart turns the orbit formula into an identity on the transverse fields. The two
holonomy sectors, exchanged by the central flip, cancel the multiplicity two. The factor is exactly one.
-/

open Quaternion Finset MeasureTheory ENNReal

namespace P4.Tor
variable {n t : ℕ} [NeZero n] [NeZero t]

theorem cq_zero {ι : Type*} (i : ι) : cq (0 : ι × Fin 3 → ℝ) i = 0 := by ext <;> simp [cq, iq]

theorem zero_Bd {δ : ℝ} (h : 0 ≤ δ) : (0 : V0 n t) ∈ Bd n t δ := fun x => by rw [cq_zero, norm_zero]; exact h

theorem abs_le_nrm_cq {ι : Type*} (y : ι × Fin 3 → ℝ) (i : ι) (c : Fin 3) : ‖y (i, c)‖ ≤ ‖cq y i‖ := by
  have h : y (i, c) ^ 2 ≤ ‖cq y i‖ ^ 2 := by
    rw [nsq]; fin_cases c <;> simp [cq, iq] <;> nlinarith [sq_nonneg (y (i, 0)), sq_nonneg (y (i, 1)), sq_nonneg (y (i, 2))]
  rw [Real.norm_eq_abs]
  exact abs_le_of_sq_le_sq h (norm_nonneg _)

theorem compact_Bd (δ : ℝ) : IsCompact (Bd n t δ) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_Bd δ) ((Metric.isBounded_closedBall (x := (0 : V0 n t)) (r := |δ|)).subset ?_)
  intro y hy
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (abs_nonneg _)]
  rintro ⟨x, c⟩
  exact (abs_le_nrm_cq y x c).trans ((hy x).trans (le_abs_self δ))

theorem vol_Bd {δ : ℝ} (h : 0 < δ) : volume (Bd n t δ) ≠ 0 ∧ volume (Bd n t δ) ≠ ∞ := by
  refine ⟨?_, (compact_Bd δ).measure_lt_top.ne⟩
  have o : IsOpen {y : V0 n t | ∀ x, ‖cq y x‖ < δ} := by
    have : {y : V0 n t | ∀ x, ‖cq y x‖ < δ} = ⋂ x, {y | ‖cq y x‖ < δ} := by ext; simp
    rw [this]; exact isOpen_iInter_of_finite fun x => isOpen_lt (continuous_cq x).norm continuous_const
  have p := o.measure_pos volume ⟨0, fun x => by rw [cq_zero, norm_zero]; exact h⟩
  exact (lt_of_lt_of_le p (measure_mono fun y hy x => (hy x).le)).ne'

/-- Jacobian factor of the chart on the transverse fields. -/
noncomputable def Jc (a : Wt n t) : ℝ := |(fderiv ℝ (Pt (n := n) (t := t)) (Lam ((0 : V0 n t), a))).det|

/-- Density on the transverse fields. -/
noncomputable def Gd (a : Wt n t) : ℝ := Jc a * ∏ e, dr (cq a.1 e)

theorem Gd1_zero {D : Set (Wt n t)} (hD : Dom D) {a : Wt n t} (ha : a ∈ D) : Gd1 ((0 : V0 n t), a) = Gd a := by
  unfold Gd1 Gd Jc
  congr 1
  refine prod_congr rfl fun e _ => ?_
  rw [Pt_Lam]
  have : wd ((0 : V0 n t), a) e = qs (cq a.1 e) := by
    unfold wd
    have z : qs (0 : ℍ[ℝ]) = 1 := by unfold qs sg; simp
    change qs (cq (0 : V0 n t) e.2) * qs (cq a.1 e) * qs (-(Ts sp e.1 (f0 0) e.2)) = _
    rw [map_zero, map_zero, cq_zero]
    change qs 0 * qs (cq a.1 e) * qs (-0) = _
    rw [neg_zero, z, one_mul, mul_one]
  rw [this, qs_im (cq_re _ _)]

/-- Two nonnegative numbers that agree up to every small error agree. -/
theorem enn_eq {A B M : ℝ≥0∞} (hM : M ≠ ∞) (h1 : ∀ ε : ℝ, 0 < ε → A ≤ B + ENNReal.ofReal ε * M)
    (h2 : ∀ ε : ℝ, 0 < ε → B ≤ A + ENNReal.ofReal ε * M) : A = B := by
  have k : ∀ {A B : ℝ≥0∞}, (∀ ε : ℝ, 0 < ε → A ≤ B + ENNReal.ofReal ε * M) → A ≤ B := fun {A B} h => by
    have T : Filter.Tendsto (fun ε : ℝ => B + ENNReal.ofReal ε * M) (nhdsWithin 0 (Set.Ioi 0)) (nhds (B + ENNReal.ofReal 0 * M)) := by
      refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
      exact tendsto_const_nhds.add (ENNReal.Tendsto.mul_const (ENNReal.continuous_ofReal.tendsto 0) (Or.inr hM))
    rw [ENNReal.ofReal_zero, zero_mul, add_zero] at T
    exact ge_of_tendsto T (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε => h ε hε)
  exact le_antisymm (k h1) (k h2)

section
variable {D : Set (Wt n t)} (hD : Dom D)
include hD

/-- The densities are uniformly close to their values at trivial gauge. -/
theorem close {ε : ℝ} (hε : 0 < ε) : ∃ δ, 0 < δ ∧ δ ≤ 1 / 8 ∧
    (∀ y ∈ Bd n t δ, ∀ a ∈ D, |Gd1 (y, a) - Gd1 ((0 : V0 n t), a)| ≤ ε) ∧
    ∀ y ∈ Bd n t δ, |∏ x, dr (cq y x) - jg 1 ^ Fintype.card (Tx n t)| ≤ ε := by
  have K : IsCompact (Bd n t (1 / 8) ×ˢ D) := (compact_Bd _).prod hD.cpt
  have U := K.uniformContinuousOn_of_continuous (Gd1_cont hD)
  obtain ⟨δ1, p1, q1⟩ := Metric.uniformContinuousOn_iff.1 U ε hε
  have C : ContinuousAt (fun y : V0 n t => ∏ x, dr (cq y x)) 0 := by
    refine tendsto_finsetProd _ fun x _ => ?_
    have pos : √(1 - ‖cq (0 : V0 n t) x‖ ^ 2) ≠ 0 := by rw [cq_zero]; simp
    exact continuousAt_const.mul ((Real.continuous_sqrt.continuousAt.comp
      (continuousAt_const.sub ((continuous_cq x).norm.continuousAt.pow 2))).inv₀ pos)
  obtain ⟨δ2, p2, q2⟩ := Metric.continuousAt_iff.1 C ε hε
  have v0 : ∏ x : Tx n t, dr (cq (0 : V0 n t) x) = jg 1 ^ Fintype.card (Tx n t) := by
    have : ∀ x : Tx n t, dr (cq (0 : V0 n t) x) = jg 1 := fun x => by rw [cq_zero]; unfold dr; simp
    rw [prod_congr rfl fun x _ => this x, prod_const, card_univ]
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min (1 / 8) (min (δ1 / 2) (δ2 / 2)) := ⟨_, rfl⟩
  have d0 : 0 < δ := by rw [hδ]; positivity
  have d1 : δ ≤ 1 / 8 := hδ ▸ min_le_left _ _
  have d2 : δ < δ1 := by have : δ ≤ δ1 / 2 := hδ ▸ (min_le_right _ _).trans (min_le_left _ _); linarith
  have d3 : δ < δ2 := by have : δ ≤ δ2 / 2 := hδ ▸ (min_le_right _ _).trans (min_le_right _ _); linarith
  have N : ∀ y ∈ Bd n t δ, dist y 0 ≤ δ := fun y hy => by
    rw [dist_zero_right, pi_norm_le_iff_of_nonneg d0.le]
    rintro ⟨x, c⟩
    exact (abs_le_nrm_cq y x c).trans (hy x)
  refine ⟨δ, d0, d1, fun y hy a ha => ?_, fun y hy => ?_⟩
  · have := q1 (y, a) ⟨Bd_mono d1 hy, ha⟩ (0, a) ⟨zero_Bd (by norm_num), ha⟩ (by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact lt_of_le_of_lt (N y hy) d2)
    rw [Real.dist_eq] at this; exact this.le
  · have := q2 (lt_of_le_of_lt (N y hy) d3)
    rw [v0, Real.dist_eq] at this; exact this.le

variable (ν : Measure SU2) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
variable {μ : Measure (Wt n t)} [μ.IsAddHaarMeasure] (hμ : MeasurePreserving (Lam (n := n) (t := t)) ((volume : Measure (V0 n t)).prod μ) volume)
include hμ

/-- **One sector.** The factor two is the centre of the gauge group. -/
theorem one_sector : MeasurableSet (Su D) ∧ ∀ F : (Lk n t → SU2) → ℝ≥0∞, Measurable F → (∀ u, F u ≤ 1) → (∀ h u, F (ug h u) = F u) →
    2 * ENNReal.ofReal (jg 1 ^ Fintype.card (Tx n t)) * ∫⁻ u in Su D, F u ∂hp ν (Lk n t)
      = ∫⁻ a in D, ENNReal.ofReal (Gd a) * F (QQ 1 a.1) ∂μ := by
  obtain ⟨r0, hr0⟩ : ∃ r0, r0 = jg 1 ^ Fintype.card (Tx n t) := ⟨_, rfl⟩
  have r0p : 0 < r0 := hr0 ▸ pow_pos jg_pos _
  haveI := haar_right ν
  have mD : MeasurableSet D := hD.cpt.isClosed.measurableSet
  have mr : Measurable fun y : V0 n t => ENNReal.ofReal (∏ x, dr (cq y x)) := by
    refine ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun x _ => ?_)
    have := (continuous_cq (ι := Tx n t) x).measurable
    unfold dr; fun_prop
  -- orbit formula at size `δ`
  have orb : ∀ δ, 0 < δ → δ ≤ 1 / 8 → (∀ y ∈ Bd n t δ, |∏ x, dr (cq y x) - r0| ≤ r0 / 2) →
      MeasurableSet (Su D) ∧ ∀ F : (Lk n t → SU2) → ℝ≥0∞, Measurable F → (∀ h u, F (ug h u) = F u) →
        2 * (∫⁻ y in Bd n t δ, ENNReal.ofReal (∏ x, dr (cq y x))) * ∫⁻ u in Su D, F u ∂hp ν (Lk n t)
          = ∫⁻ y in Bd n t δ, ∫⁻ a in D, ENNReal.ofReal (Gd1 (y, a)) * F (QQ 1 a.1) ∂μ := fun δ d0 d1 hc => by
    have v0 : 2 * (∫⁻ y in Bd n t δ, ENNReal.ofReal (∏ x, dr (cq y x))) ≠ 0 := by
      refine mul_ne_zero two_ne_zero (ne_of_gt (lt_of_lt_of_le ?_ (setLIntegral_mono mr fun y hy =>
        ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 (hc y hy)).1] : r0 / 2 ≤ ∏ x, dr (cq y x)))))
      rw [setLIntegral_const]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by linarith)).ne' (vol_Bd d0).1
    obtain ⟨m, f⟩ := ou_main ν (Ou_meas hD d1) v0 (fun u hu => ou_two hD d1 ν hu) fun u hu => ou_none hD ν hu
    exact ⟨m, fun F mF iF => (f F mF iF).trans (Ou_int hD d1 ν hμ mF iF)⟩
  obtain ⟨δ0, a0, a1, -, a2⟩ := close hD (half_pos r0p)
  rw [← hr0] at a2 ⊢
  refine ⟨(orb δ0 a0 a1 a2).1, fun F mF bF iF => ?_⟩
  obtain ⟨I, hI⟩ : ∃ I, I = ∫⁻ u in Su D, F u ∂hp ν (Lk n t) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = ∫⁻ a in D, F (QQ 1 a.1) ∂μ := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = ∫⁻ a in D, ENNReal.ofReal (Gd a) * F (QQ 1 a.1) ∂μ := ⟨_, rfl⟩
  have mFQ : Measurable fun a : Wt n t => F (QQ 1 a.1) := mF.comp ((measurable_QQ 1).comp measurable_subtype_coe)
  have I1 : I ≤ 1 := by
    rw [hI]
    refine (lintegral_mono fun u => bF u).trans ?_
    rw [lintegral_one, Measure.restrict_apply_univ]; exact prob_le_one
  have Mf : M ≠ ∞ := by
    rw [hM]
    refine ne_top_of_le_ne_top (hD.cpt.measure_lt_top (μ := μ)).ne ((lintegral_mono fun a => bF _).trans ?_)
    rw [lintegral_one, Measure.restrict_apply_univ]
  have Nf : 2 * I + M ≠ ∞ := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ne_top_of_le_ne_top one_ne_top I1), Mf⟩
  rw [← hI, ← hH]
  have oadd : ∀ {x y ε : ℝ}, 0 < ε → |x - y| ≤ ε → ENNReal.ofReal x ≤ ENNReal.ofReal y + ENNReal.ofReal ε := fun {x y ε} _ h =>
    (ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 h).2] : x ≤ y + ε)).trans ENNReal.ofReal_add_le
  have main : ∀ ε : ℝ, 0 < ε → 2 * ENNReal.ofReal r0 * I ≤ H + ENNReal.ofReal ε * (2 * I + M)
      ∧ H ≤ 2 * ENNReal.ofReal r0 * I + ENNReal.ofReal ε * (2 * I + M) := fun ε hε => by
    obtain ⟨δ, d0, d1, c1, c2⟩ := close hD (lt_min hε (half_pos r0p))
    rw [← hr0] at c2
    have c2' : ∀ y ∈ Bd n t δ, |∏ x, dr (cq y x) - r0| ≤ ε := fun y hy => (c2 y hy).trans (min_le_left _ _)
    have E := (orb δ d0 d1 fun y hy => (c2 y hy).trans (min_le_right _ _)).2 F mF iF
    rw [← hI] at E
    obtain ⟨b, hb⟩ : ∃ b, b = volume (Bd n t δ) := ⟨_, rfl⟩
    obtain ⟨b0, b1⟩ := vol_Bd (n := n) (t := t) d0
    rw [← hb] at b0 b1
    obtain ⟨R, hR⟩ : ∃ R, R = ∫⁻ y in Bd n t δ, ENNReal.ofReal (∏ x, dr (cq y x)) := ⟨_, rfl⟩
    rw [← hR] at E
    have R1 : R ≤ (ENNReal.ofReal r0 + ENNReal.ofReal ε) * b := by
      rw [hR, hb, ← setLIntegral_const]
      exact setLIntegral_mono measurable_const fun y hy => oadd hε (c2' y hy)
    have R2 : ENNReal.ofReal r0 * b ≤ R + ENNReal.ofReal ε * b := by
      rw [hR, hb, ← setLIntegral_const, ← setLIntegral_const, ← lintegral_add_left mr]
      exact setLIntegral_mono (mr.add_const _) fun y hy => oadd hε (by rw [abs_sub_comm]; exact c2' y hy)
    have in1 : ∀ y ∈ Bd n t δ, ∫⁻ a in D, ENNReal.ofReal (Gd1 (y, a)) * F (QQ 1 a.1) ∂μ ≤ H + ENNReal.ofReal ε * M := fun y hy => by
      rw [hH, hM, ← lintegral_const_mul _ mFQ, ← lintegral_add_right _ (mFQ.const_mul _)]
      refine setLIntegral_mono' mD fun a ha => ?_
      rw [← add_mul, ← Gd1_zero hD ha]
      exact mul_le_mul_left (oadd hε ((c1 y hy a ha).trans (min_le_left _ _))) _
    have in2 : ∀ y ∈ Bd n t δ, H ≤ (∫⁻ a in D, ENNReal.ofReal (Gd1 (y, a)) * F (QQ 1 a.1) ∂μ) + ENNReal.ofReal ε * M := fun y hy => by
      rw [hH, hM, ← lintegral_const_mul _ mFQ, ← lintegral_add_right _ (mFQ.const_mul _)]
      refine setLIntegral_mono' mD fun a ha => ?_
      rw [← add_mul, ← Gd1_zero hD ha]
      exact mul_le_mul_left (oadd hε (by rw [abs_sub_comm]; exact (c1 y hy a ha).trans (min_le_left _ _))) _
    have B1 : 2 * R * I ≤ (H + ENNReal.ofReal ε * M) * b := by
      rw [E, hb, ← setLIntegral_const]
      exact setLIntegral_mono' (isClosed_Bd δ).measurableSet in1
    have B2 : H * b ≤ 2 * R * I + ENNReal.ofReal ε * M * b := by
      rw [E, hb, ← setLIntegral_const, ← setLIntegral_const, ← lintegral_add_right _ measurable_const]
      exact setLIntegral_mono' (isClosed_Bd δ).measurableSet in2
    constructor
    · refine (ENNReal.mul_le_mul_iff_left b0 b1).1 ?_
      calc 2 * ENNReal.ofReal r0 * I * b = 2 * I * (ENNReal.ofReal r0 * b) := by ring
        _ ≤ 2 * I * (R + ENNReal.ofReal ε * b) := by gcongr
        _ = 2 * R * I + ENNReal.ofReal ε * (2 * I) * b := by ring
        _ ≤ (H + ENNReal.ofReal ε * M) * b + ENNReal.ofReal ε * (2 * I) * b := by gcongr
        _ = _ := by ring
    · refine (ENNReal.mul_le_mul_iff_left b0 b1).1 ?_
      calc H * b ≤ 2 * R * I + ENNReal.ofReal ε * M * b := B2
        _ ≤ 2 * ((ENNReal.ofReal r0 + ENNReal.ofReal ε) * b) * I + ENNReal.ofReal ε * M * b := by gcongr
        _ = _ := by ring
  exact enn_eq Nf (fun ε h => (main ε h).1) fun ε h => (main ε h).2

/-! ### The two sectors -/

omit hD hμ [μ.IsAddHaarMeasure] [ν.IsHaarMeasure] [IsProbabilityMeasure ν] ν in
/-- Central sign on the last layer of the third direction. -/
noncomputable def zc (e : Lk n t) : SU2 := if e.1 = 2 ∧ e.2.2.2.val + 1 = t then -1 else 1

omit hD hμ [μ.IsAddHaarMeasure] [ν.IsHaarMeasure] [IsProbabilityMeasure ν] ν in
/-- Central flip. -/
noncomputable def fl (u : Lk n t → SU2) : Lk n t → SU2 := fun e => zc e * u e * 1

omit hD hμ [μ.IsAddHaarMeasure] [ν.IsHaarMeasure] [IsProbabilityMeasure ν] ν in
theorem zc_coe (e : Lk n t) : (zc e : ℍ[ℝ]) = (zz (-1) e.1 e.2 : ℍ[ℝ]) := by
  unfold zc zz; split_ifs <;> simp

omit hD hμ [μ.IsAddHaarMeasure] [ν.IsHaarMeasure] [IsProbabilityMeasure ν] ν in
theorem fl_coe (u : Lk n t → SU2) (e : Lk n t) : (fl u e : ℍ[ℝ]) = (zz (-1) e.1 e.2 : ℍ[ℝ]) * u e := by
  unfold fl; rw [mul_one, Metric.unitSphere.coe_mul, zc_coe]

omit hD hμ [μ.IsAddHaarMeasure] [ν.IsHaarMeasure] [IsProbabilityMeasure ν] ν in
theorem fl_fl (u : Lk n t → SU2) : fl (fl u) = u := by
  funext e; apply Subtype.ext
  rw [fl_coe, fl_coe, ← mul_assoc, ← Quaternion.coe_mul]
  rcases zz_sq (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1) e.1 e.2 with q | q <;> rw [q] <;> simp

omit hD hμ [μ.IsAddHaarMeasure] [ν.IsHaarMeasure] [IsProbabilityMeasure ν] ν in
theorem ug_fl (h : Tx n t → SU2) (u : Lk n t → SU2) : ug h (fl u) = fl (ug h u) := by
  funext e; apply Subtype.ext
  rw [fl_coe, ug_coe, ug_coe, fl_coe, ← mul_assoc, ← Quaternion.coe_commutes, ← mul_assoc, ← mul_assoc]

omit hμ [μ.IsAddHaarMeasure] [ν.IsHaarMeasure] [IsProbabilityMeasure ν] ν in
/-- The two sectors do not meet. -/
theorem sectors_disjoint : Disjoint (Su D) (fl ⁻¹' Su D) := by
  rw [Set.disjoint_left]
  rintro u ⟨k, a, ha, e1⟩ ⟨l, b, hb, e2⟩
  have e3 : fl (ug (fun x => l x * (k x)⁻¹) (QQ 1 a.1)) = QQ 1 b.1 := by
    rw [← e1, ug_ug, ← e2, ug_fl]; congr 2; funext x; simp
  obtain ⟨h, hh⟩ : ∃ h, h = fun x => l x * (k x)⁻¹ := ⟨_, rfl⟩
  rw [← hh] at e3
  have R : Rel sp (-1) (qf h) (fun i x => qs (f1 i a.1 x)) (fun i x => qs (f1 i b.1 x)) := fun i x => by
    have := congrArg (fun q : SU2 => (q : ℍ[ℝ])) (congrFun e3 (i, x))
    rw [fl_coe, ug_coe, QQ_coe _ _ ((dom_sm hD ha _).trans (by norm_num)), QQ_coe _ _ ((dom_sm hD hb _).trans (by norm_num))] at this
    rw [star_mul, Quaternion.star_coe, ← mul_assoc, ← Quaternion.coe_commutes]
    exact this.symm
  have := (uniq sp (hD.tr a ha) (hD.tr b hb) (Or.inr rfl) (hD.okm a ha) (hD.okm b hb) (fun x => su_norm (h x)) R).1
  norm_num at this

/-- **The gauge fixed integral, factor exactly one.** `Su D` and its image under the central flip are the configurations
gauge equivalent to an admissible transverse field, with either sign of the third holonomy. -/
theorem exact_factor (F : (Lk n t → SU2) → ℝ≥0∞) (mF : Measurable F) (bF : ∀ u, F u ≤ 1) (iF : ∀ h u, F (ug h u) = F u)
    (fF : ∀ u, F (fl u) = F u) :
    ENNReal.ofReal (jg 1 ^ Fintype.card (Tx n t)) * ∫⁻ u in Su D ∪ fl ⁻¹' Su D, F u ∂hp ν (Lk n t)
      = ∫⁻ a in D, ENNReal.ofReal (Gd a) * F (QQ 1 a.1) ∂μ := by
  haveI := haar_right ν
  obtain ⟨mS, f⟩ := one_sector hD ν hμ
  have mp : MeasurePreserving (fl (n := n) (t := t)) (hp ν (Lk n t)) (hp ν (Lk n t)) := mp_pi ν zc fun _ => 1
  have e : ∫⁻ u in fl ⁻¹' Su D, F u ∂hp ν (Lk n t) = ∫⁻ u in Su D, F u ∂hp ν (Lk n t) := by
    rw [← mp.setLIntegral_comp_preimage mS mF]
    exact lintegral_congr fun u => (fF u).symm
  rw [lintegral_union (mp.measurable mS) (sectors_disjoint hD), e, ← f F mF bF iF]
  ring

end

end P4.Tor
