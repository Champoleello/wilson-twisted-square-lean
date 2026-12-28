import P4Uniform.ZPt

/-!
# The integral over the chart: Gaussian constant times `1 + O (1 / M)`
-/

open Quaternion Finset MeasureTheory ENNReal ProbabilityTheory

namespace P4.Tor
variable {n t : ℕ} [NeZero n] [NeZero t]

/-- Boltzmann weight restricted to small action. -/
noncomputable def Fs (β ε : ℝ) (U : Lk n t → SU2) : ℝ≥0∞ :=
  {U : Lk n t → SU2 | St (fun i x => U (i, x)) ≤ ε}.indicator (fun U => ENNReal.ofReal (Real.exp (-(β * St fun i x => U (i, x))))) U

theorem measurable_Fs (β ε : ℝ) : Measurable (Fs (n := n) (t := t) β ε) :=
  ((continuous_const.mul continuous_St).neg.rexp.measurable.ennreal_ofReal).indicator (isClosed_le continuous_St continuous_const).measurableSet

/-- The chart integral. -/
noncomputable def Ich (μ : Measure (Wt n t)) (β ε σ : ℝ) : ℝ≥0∞ :=
  ∫⁻ a in Da n t σ, ENNReal.ofReal (Jc a * ∏ e, dr (cq a.1 e)) * Fs β ε (rb (QQ 1 a.1)) ∂μ

theorem Da_meas (σ : ℝ) : MeasurableSet (Da n t σ) := by
  have : Da n t σ = (⋂ e, {a : Wt n t | ‖cq a.1 e‖ ≤ 1 / 4}) ∩ {a | Kn (fa a) ≤ σ} := by ext; simp [Da]
  rw [this]
  exact (MeasurableSet.iInter fun e => (isClosed_le ((continuous_cq e).comp continuous_subtype_val).norm continuous_const).measurableSet).inter
    (isClosed_le continuous_Kn continuous_const).measurableSet

theorem Fs_rb (β ε : ℝ) (a : Wt n t) : Fs β ε (rb (QQ 1 a.1)) = if Sa a.1 ≤ ε then ENNReal.ofReal (Real.exp (-(β * Sa a.1))) else 0 := by
  unfold Fs; rw [Set.indicator_apply]; rfl

section
variable (hnt : n ≤ t) {M : ℝ} (hM : (n : ℝ) ≤ M) (μ : Measure (Wt n t)) [μ.IsAddHaarMeasure]

/-- The region in whitened coordinates. -/
def Rg (n t : ℕ) [NeZero n] [NeZero t] (β ε σ : ℝ) : Set (X3 n t) := {s | (√β)⁻¹ • Psi s ∈ Da n t σ ∧ Sa ((√β)⁻¹ • Psi s).1 ≤ ε}

include hnt in
/-- The chart integral in whitened coordinates. -/
theorem Ich_eq {β ε σ : ℝ} (hβ : 0 < β) (hs : (n : ℝ) ^ 2 * σ ≤ 1 / 13200) :
    Ich μ β ε σ = ENNReal.ofReal (jg 1 ^ Fintype.card (Lk n t)) * ZW μ β
      * ∫⁻ s, (Rg n t β ε σ).indicator (fun s => ENNReal.ofReal (Real.exp (FF β ((√β)⁻¹ • Psi s)))) s ∂nuT n t := by
  obtain ⟨G, hG⟩ : ∃ G : Wt n t → ℝ≥0∞, G = fun a => ({a : Wt n t | a ∈ Da n t σ ∧ Sa a.1 ≤ ε}).indicator (fun a => ENNReal.ofReal (Real.exp (FF β a))) a := ⟨_, rfl⟩
  have mFF : Measurable (FF (n := n) (t := t) β) := by
    unfold FF
    simp only [prod_dr]
    exact (((measurable_Jc.mul (measurable_drp.div_const _)).log).sub (measurable_Sa.const_mul β)).add ((continuous_Kn.measurable.const_mul β).div_const 2)
  have mG : Measurable G := by
    rw [hG]
    exact mFF.exp.ennreal_ofReal.indicator ((Da_meas σ).inter (measurable_Sa measurableSet_Iic))
  have J := pow_pos jg_pos (Fintype.card (Lk n t))
  have r : (√β)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hβ).ne'
  have E : Ich μ β ε σ = ∫⁻ a, (ENNReal.ofReal (jg 1 ^ Fintype.card (Lk n t)) * G a) * ENNReal.ofReal (wg β a) ∂μ := by
    unfold Ich
    rw [← lintegral_indicator (Da_meas σ)]
    refine lintegral_congr fun a => ?_
    rw [hG]
    by_cases h1 : a ∈ Da n t σ
    · rw [Set.indicator_of_mem h1, Fs_rb]
      by_cases h2 : Sa a.1 ≤ ε
      · have m : a ∈ {a : Wt n t | a ∈ Da n t σ ∧ Sa a.1 ≤ ε} := ⟨h1, h2⟩
        rw [if_pos h2]
        simp only [Set.indicator_of_mem m]
        obtain ⟨s, hs'⟩ : ∃ s : X3 n t, (√β)⁻¹ • Psi s = a := ⟨Psi.symm (√β • a), by
          rw [ContinuousLinearEquiv.apply_symm_apply, smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.2 hβ).ne', one_smul]⟩
        have two : ∑ e, ‖cq a.1 e‖ ^ 2 ≤ 1 / 13200 := (two_links a).trans ((mul_le_mul_of_nonneg_left h1.2 (sq_nonneg _)).trans hs)
        have q := (FF_near hnt le_rfl hβ s (by rw [hs']; exact h1.1) (by rw [hs']; exact two)).2
        rw [hs'] at q
        rw [← ENNReal.ofReal_mul' (Real.exp_pos _).le, q, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
      · have m : a ∉ {a : Wt n t | a ∈ Da n t σ ∧ Sa a.1 ≤ ε} := fun h => h2 h.2
        rw [if_neg h2]; simp only [Set.indicator_of_notMem m]; simp
    · have m : a ∉ {a : Wt n t | a ∈ Da n t σ ∧ Sa a.1 ≤ ε} := fun h => h1 h.1
      rw [Set.indicator_of_notMem h1]; simp only [Set.indicator_of_notMem m]; simp
  rw [E, gauss_W μ hβ (mG.const_mul _), lintegral_const_mul (f := fun s => G ((√β)⁻¹ • Psi s)) _ (mG.comp ((continuous_const_smul _).comp Psi.continuous).measurable), hG]
  rw [← mul_assoc, mul_comm (ZW μ β)]
  rfl

/-- Inverse of the admissible size of the coefficients. -/
noncomputable def LL (A : ℝ) : ℝ := (cS KT (8 * A))⁻¹
/-- Constant of the threshold. -/
noncomputable def CI (A : ℝ) : ℝ := 10 ^ 20 * LL A ^ 4

theorem KT1 : 1 ≤ KT := KT_ge.2.1

theorem LL_facts {A : ℝ} (hA : 8 * KT ≤ A) : 1 ≤ LL A ∧ KT ^ 3 ≤ LL A ∧ A ≤ LL A ∧ cS KT (8 * A) = (LL A)⁻¹ := by
  have K1 := KT1
  have A1 : 1 ≤ A := by linarith
  have e : LL A = 1000 * KT * ((8 * A) ^ 2 + 8 * KT + 8) := by unfold LL cS cA; rw [one_div, inv_inv]
  have a : KT * A ^ 2 ≤ LL A := by rw [e]; nlinarith [mul_nonneg (show 0 ≤ KT by linarith) (sq_nonneg A), mul_nonneg (show 0 ≤ KT by linarith) (show 0 ≤ KT by linarith)]
  have b : A ≤ KT * A ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.2 K1) (sq_nonneg A)]
  have c : KT ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  refine ⟨by linarith, ?_, by linarith, by unfold LL; rw [inv_inv]⟩
  have := mul_le_mul_of_nonneg_left c (show 0 ≤ KT by linarith)
  linarith [show KT ^ 3 = KT * KT ^ 2 by ring]

/-- Consequences of `CI A * M ^ 5 ≤ β`. -/
theorem small {A β M : ℝ} (hA : 8 * KT ≤ A) (M1 : 1 ≤ M) (h : CI A * M ^ 5 ≤ β) :
    0 < β ∧ (√β)⁻¹ ≤ cS KT (8 * A) / M ^ 2 ∧ 107000 / β ≤ cS KT (8 * A) / M ^ 4 ∧ M ^ 2 * (A * M ^ 3 / β) ≤ 1 / 10 ^ 20
      ∧ 10 ^ 20 * KT ^ 5 * M ^ 4 ≤ β ∧ 10 ^ 20 * KT ^ 3 * M ^ 4 ≤ β := by
  obtain ⟨L1, L3, LA, e⟩ := LL_facts hA
  have K1 := KT1
  obtain ⟨L, hL⟩ : ∃ L, L = LL A := ⟨_, rfl⟩
  rw [← hL] at L1 L3 LA e
  unfold CI at h
  rw [← hL] at h
  have L0 : 0 < L := by linarith
  have M0 : 0 < M := by linarith
  have p : 0 < 10 ^ 20 * L ^ 4 * M ^ 5 := by positivity
  have β0 : 0 < β := p.trans_le h
  have m45 : M ^ 4 ≤ M ^ 5 := pow_le_pow_right₀ M1 (by norm_num)
  have l4 : ∀ k ≤ 4, L ^ k ≤ L ^ 4 := fun k hk => pow_le_pow_right₀ L1 hk
  refine ⟨β0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e, inv_eq_one_div, div_le_div_iff₀ (Real.sqrt_pos.2 β0) (by positivity), one_mul, inv_mul_eq_div, le_div_iff₀ L0]
    refine Real.le_sqrt_of_sq_le (le_trans ?_ h)
    calc (M ^ 2 * L) ^ 2 = L ^ 2 * M ^ 4 := by ring
      _ ≤ L ^ 4 * M ^ 5 := mul_le_mul (l4 2 (by norm_num)) m45 (by positivity) (by positivity)
      _ ≤ _ := by nlinarith [show 0 < L ^ 4 * M ^ 5 by positivity]
  · rw [e, div_le_div_iff₀ β0 (by positivity), inv_mul_eq_div, le_div_iff₀ L0]
    refine le_trans ?_ h
    have : L ^ 1 * M ^ 4 ≤ L ^ 4 * M ^ 5 := mul_le_mul (l4 1 (by norm_num)) m45 (by positivity) (by positivity)
    nlinarith [show 0 < L ^ 4 * M ^ 5 by positivity]
  · rw [← mul_div_assoc, div_le_div_iff₀ β0 (by positivity)]
    refine le_trans ?_ (h.trans (one_mul β).ge)
    have : A * M ^ 5 ≤ L ^ 4 * M ^ 5 := mul_le_mul_of_nonneg_right (LA.trans ((pow_one L).ge.trans (l4 1 (by norm_num)))) (by positivity)
    nlinarith
  · refine le_trans ?_ h
    have k5 : KT ^ 5 ≤ L ^ 4 := by
      calc KT ^ 5 ≤ KT ^ 6 := pow_le_pow_right₀ K1 (by norm_num)
        _ = (KT ^ 3) ^ 2 := by ring
        _ ≤ L ^ 2 := pow_le_pow_left₀ (by positivity) L3 2
        _ ≤ _ := l4 2 (by norm_num)
    have : KT ^ 5 * M ^ 4 ≤ L ^ 4 * M ^ 5 := mul_le_mul k5 m45 (by positivity) (by positivity)
    nlinarith
  · refine le_trans ?_ h
    have : KT ^ 3 * M ^ 4 ≤ L ^ 4 * M ^ 5 := mul_le_mul (L3.trans ((pow_one L).ge.trans (l4 1 (by norm_num)))) m45 (by positivity) (by positivity)
    nlinarith

theorem Kn_scale {β : ℝ} (hβ : 0 < β) (s : X3 n t) : Kn (fa ((√β)⁻¹ • Psi s)) = Kn (fa (Psi s)) / β := by
  rw [Kn_smul, inv_pow, Real.sq_sqrt hβ.le, inv_mul_eq_div]

variable (tM : (t : ℝ) ≤ M) (M1 : 1 ≤ M) {A β : ℝ} (hA : 8 * KT ≤ A) (hβ : CI A * M ^ 5 ≤ β)
include hnt hM tM M1 hA hβ

/-- **Upper bound for the chart integral.** -/
theorem Ich_le : Ich μ β (A * M ^ 3 / β) (8 * (A * M ^ 3 / β)) ≤
    ENNReal.ofReal (jg 1 ^ Fintype.card (Lk n t)) * ZW μ β * ENNReal.ofReal (Real.exp (cN KT / M)) := by
  obtain ⟨β0, b1, b2, b3, -, -⟩ := small hA M1 hβ
  have K1 := KT1
  have A0 : 1 ≤ A := by linarith
  have M0 : 0 < M := by linarith
  have e0 : 0 ≤ A * M ^ 3 / β := by positivity
  have n2 : (n : ℝ) ^ 2 * (8 * (A * M ^ 3 / β)) ≤ 1 / 13200 := by
    have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg n) hM 2) e0
    linarith
  rw [Ich_eq hnt μ β0 n2]
  refine mul_le_mul_right ?_ _
  obtain ⟨D, hD⟩ : ∃ D, D = Rg n t β (A * M ^ 3 / β) (8 * (A * M ^ 3 / β)) := ⟨_, rfl⟩
  rw [← hD]
  have dN : ∀ s ∈ D, Kn (fa (Psi s)) ≤ 8 * A * M ^ 3 := fun s hs => by
    rw [hD] at hs
    have := hs.1.2
    rw [Kn_scale β0, div_le_iff₀ β0] at this
    refine this.trans (le_of_eq ?_); field_simp
  have dF : ∀ s ∈ D, |FF β ((√β)⁻¹ • Psi s) + (√β)⁻¹ * PF (QF hnt hM) s| ≤ 107000 / β * UF (qF hnt hM) s := fun s hs => by
    rw [hD] at hs
    exact (FF_near hnt hM β0 s hs.1.1 ((two_links _).trans ((mul_le_mul_of_nonneg_left hs.1.2 (sq_nonneg _)).trans n2))).1
  obtain ⟨r, hr⟩ : ∃ r, r = √(8 * A * M ^ 3) := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by rw [hr]; positivity
  have r2 : r ^ 2 = 8 * A * M ^ 3 := by rw [hr]; exact Real.sq_sqrt (by positivity)
  have g0 : 0 ≤ (√β)⁻¹ := by positivity
  have s0 : 0 ≤ 107000 / β := by positivity
  obtain ⟨c1, c2, c3⟩ := cards (n := n) (t := t) hM tM
  haveI : IsProbabilityMeasure (muP (fun p : Empty × Fin 3 => m0 p.1)) := by
    obtain ⟨p1, p2, -⟩ := marginals (μ := fun p : Empty × Fin 3 => m0 p.1) (κ := fun p : Fin (Nm n t) × Fin 3 => k1 n t p.1) (fun p => m0_pos p.1) fun p => k1_pos p.1
    rw [← p2]; exact Measure.isProbabilityMeasure_map (measurable_pi_lambda _ fun j => measurable_pi_apply _).aemeasurable
  have E := exp_normF (Q := QF hnt hM) (q := qF hnt hM) (A := 8 * A) (τ := -(√β)⁻¹) (σ := 107000 / β) (fun j => m0_pos j) (fun j => k1_pos j) K1 (by linarith) M1
    (by rw [abs_neg, abs_of_nonneg g0]; exact b1) s0 b2 c1 c2 c3 D (fun s hs => by rw [Nsq_all]; exact dN s hs)
    (fun s => FF β ((√β)⁻¹ • Psi s)) (B := 107000 / β * (KT * M * (8 * A * M ^ 3) ^ 2 + KT * M ^ 2 * (8 * A * M ^ 3)) + (√β)⁻¹ * (6 * (KT * √M * r ^ 3)))
    (fun s hs => by
      have a := dF s hs
      have b := mul_le_mul_of_nonneg_left (UF_abs hnt hM s (dN s hs)) s0
      have c := mul_le_mul_of_nonneg_left (PF_abs hnt hM s r0 (by rw [r2]; exact dN s hs)) g0
      have d : |(√β)⁻¹ * PF (QF hnt hM) s| ≤ (√β)⁻¹ * (6 * (KT * √M * r ^ 3)) := by rw [abs_mul, abs_of_nonneg g0]; exact c
      rw [abs_le] at a d ⊢
      constructor <;> linarith [a.1, a.2, d.1, d.2])
    (fun s hs => by
      have a := (abs_le.1 (dF s hs)).2
      have : 0 ≤ 107000 / β * (KT * M ^ 3) := by positivity
      linarith)
    (fun _ => 1) (fun _ => 1) measurable_const measurable_const (by simp) (by simp)
  simpa using E

end
end P4.Tor
