import P4Uniform.Perron
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Trace formula for a continuous symmetric kernel

The integral of a cyclic product of `t ≥ 2` kernels is the sum of the `t`-th powers of the eigenvalues.
-/

open MeasureTheory Finset Module.End

namespace P4
local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-- An orthonormal family in a separable space is countable. -/
theorem countable_on {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace.SeparableSpace E] {v : ι → E}
    (hv : Orthonormal ℝ v) : Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i => Metric.ball (v i) (1 / 2)) ?_ (fun i => Metric.isOpen_ball) fun i => ⟨v i, Metric.mem_ball_self (by norm_num)⟩
  intro i j hij
  refine Metric.ball_disjoint_ball ?_
  rw [dist_eq_norm]
  have h : ‖v i - v j‖ ^ 2 = 2 := by
    rw [@norm_sub_sq_real, hv.1 i, hv.1 j, hv.2 hij]; norm_num
  nlinarith [norm_nonneg (v i - v j)]

theorem of_on {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {v : ι → E} (h : Orthonormal ℝ v)
    (sp : (Submodule.span ℝ (Set.range v))ᗮ = ⊥) : ∃ b : HilbertBasis ι ℝ E, ∀ i, b i = v i :=
  ⟨HilbertBasis.mkOfOrthogonalEqBot h sp, fun i => by rw [HilbertBasis.coe_mkOfOrthogonalEqBot]⟩

universe u v in
/-- Hilbert basis adapted to an orthogonal decomposition. -/
theorem adapted {E : Type u} {κ : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (V : κ → Submodule ℝ E) [∀ r, CompleteSpace (V r)]
    (o : OrthogonalFamily ℝ (fun r => V r) fun r => (V r).subtypeₗᵢ) (sp : (⨆ r, V r)ᗮ = ⊥) :
    ∃ (ι : Type (max u v)) (b : HilbertBasis ι ℝ E) (l : ι → κ), ∀ i, b i ∈ V (l i) := by
  choose w b hb using fun r : κ => exists_hilbertBasis ℝ (V r)
  obtain ⟨v, hv⟩ : ∃ v : (Σ r, w r) → E, ∀ a, v a = ((b a.1 a.2 : V a.1) : E) := ⟨_, fun _ => rfl⟩
  have o' : Orthonormal ℝ v := by
    have := o.orthonormal_sigma_orthonormal fun r => (b r).orthonormal
    have e : v = fun a => (V a.1).subtypeₗᵢ (b a.1 a.2) := funext hv
    rw [e]; exact this
  have sp' : (Submodule.span ℝ (Set.range v))ᗮ = ⊥ := by
    rw [eq_bot_iff, ← sp]
    intro x hx
    rw [Submodule.mem_orthogonal'] at hx ⊢
    intro y hy
    refine Submodule.iSup_induction _ (motive := fun y => ⟪x, y⟫ = 0) hy (fun r z hz => ?_) (by simp) fun y z hy hz => by rw [inner_add_right, hy, hz, add_zero]
    have h := (b r).hasSum_repr ⟨z, hz⟩
    have h2 := (h.mapL (V r).subtypeL).mapL (innerSL ℝ x)
    have z0 : (fun i => innerSL ℝ x ((V r).subtypeL ((b r).repr ⟨z, hz⟩ i • b r i))) = fun _ => 0 := by
      funext i
      change ⟪x, (((b r).repr ⟨z, hz⟩ i • b r i : V r) : E)⟫ = 0
      rw [Submodule.coe_smul, real_inner_smul_right, hx _ (Submodule.subset_span ⟨⟨r, i⟩, hv _⟩), mul_zero]
    rw [z0] at h2
    exact h2.unique hasSum_zero
  obtain ⟨B, hB⟩ := of_on o' sp'
  exact ⟨(Σ r, w r), B, Sigma.fst, fun a => by rw [hB, hv]; exact (b a.1 a.2).2⟩

universe u in
/-- Hilbert basis of eigenvectors. -/
theorem eig_basis {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {T : E →L[ℝ] E}
    (hc : IsCompactOperator T) (hs : ∀ f g, ⟪T f, g⟫ = ⟪f, T g⟫) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℝ E) (l : ι → ℝ), ∀ i, T (b i) = l i • b i := by
  have hs' : T.IsSymmetric := hs
  have cl : ∀ r : ℝ, IsClosed (eigenspace (T : Module.End ℝ E) r : Set E) := fun r => by
    have : (eigenspace (T : Module.End ℝ E) r : Set E) = {x | T x = r • x} := by ext x; exact mem_eigenspace_iff
    rw [this]; exact isClosed_eq T.continuous (continuous_const_smul r)
  haveI : ∀ r : ℝ, CompleteSpace (eigenspace (T : Module.End ℝ E) r) := fun r => (cl r).completeSpace_coe
  obtain ⟨ι, b, l, h⟩ := adapted (fun r : ℝ => eigenspace (T : Module.End ℝ E) r) hs'.orthogonalFamily_eigenspaces
    (ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hs')
  exact ⟨ι, b, l, fun i => mem_eigenspace_iff.1 (h i)⟩

set_option linter.unusedSectionVars false
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (K : CK X)

/-- Iterated kernel, `m + 1` steps. -/
noncomputable def kp : ℕ → X → X → ℝ
  | 0 => K.k
  | m + 1 => fun x y => ∫ z, K.k x z * kp m z y ∂μ

theorem kp_cont (m : ℕ) : Continuous fun p : X × X => kp μ K m p.1 p.2 := by
  induction m with
  | zero => exact K.cont
  | succ m ih =>
    have := continuous_parametric_integral_of_continuous (μ := μ) (f := fun (p : X × X) (z : X) => K.k p.1 z * kp μ K m z p.2)
      ((K.cont.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).mul
        (ih.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))) isCompact_univ
    simp only [Measure.restrict_univ] at this
    exact this

theorem kp_pos (m : ℕ) (x y : X) : 0 ≤ kp μ K m x y := by
  induction m generalizing x with
  | zero => exact (K.pos x y).le
  | succ m ih => exact integral_nonneg fun z => mul_nonneg (K.pos _ _).le (ih z)

theorem kp_row (m : ℕ) (x : X) : Continuous (kp μ K m x) := (kp_cont μ K m).comp (Continuous.prodMk_right x)
theorem kp_col (m : ℕ) (y : X) : Continuous fun x => kp μ K m x y := (kp_cont μ K m).comp (Continuous.prodMk_left y)

theorem int_c {f : X → ℝ} (hf : Continuous f) : Integrable f μ := (memLp_cont μ hf).integrable one_le_two

/-- Action of the iterated kernel on an eigenfunction. -/
theorem kp_eig {f : X → ℝ} (hf : MemLp f 2 μ) {l : ℝ} (h : ∀ᵐ x ∂μ, ∫ y, K.k x y * f y ∂μ = l * f x) (m : ℕ) (x : X) :
    ∫ y, kp μ K m x y * f y ∂μ = l ^ m * ∫ y, K.k x y * f y ∂μ := by
  induction m generalizing x with
  | zero => simp [kp]
  | succ m ih =>
    have fi := hf.integrable one_le_two
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (f := fun p : X × X => K.k x p.2 * kp μ K m p.2 p.1)
      ((((K.cont_right x).comp continuous_snd).mul ((kp_cont μ K m).comp continuous_swap)).continuousOn)
    have I : Integrable (fun p : X × X => (K.k x p.2 * kp μ K m p.2 p.1) * f p.1) (μ.prod μ) :=
      (fi.comp_fst μ).bdd_mul (((K.cont_right x).comp continuous_snd).mul ((kp_cont μ K m).comp continuous_swap)).aestronglyMeasurable
        (.of_forall fun p => hC p trivial)
    calc ∫ y, kp μ K (m + 1) x y * f y ∂μ = ∫ y, ∫ z, (K.k x z * kp μ K m z y) * f y ∂μ ∂μ := by
          refine integral_congr_ae (.of_forall fun y => ?_)
          exact (integral_mul_const _ _).symm
      _ = ∫ z, ∫ y, (K.k x z * kp μ K m z y) * f y ∂μ ∂μ := integral_integral_swap I
      _ = ∫ z, K.k x z * (l ^ m * ∫ y, K.k z y * f y ∂μ) ∂μ := by
          refine integral_congr_ae (.of_forall fun z => ?_)
          dsimp only
          rw [← ih z, ← integral_const_mul]
          exact integral_congr_ae (.of_forall fun y => by dsimp only; ring)
      _ = ∫ z, l ^ (m + 1) * (K.k x z * f z) ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [h] with z hz
          rw [hz]; ring
      _ = _ := integral_const_mul _ _

section tr
variable {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (ae : ∀ f : Lp ℝ 2 μ, T f =ᵐ[μ] fun x => ∫ y, K.k x y * f y ∂μ)
  {ι : Type*} (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) {l : ι → ℝ} (hb : ∀ i, T (b i) = l i • b i)
include ae hb

theorem eig_ae (i : ι) : ∀ᵐ x ∂μ, ∫ y, K.k x y * b i y ∂μ = l i * b i x := by
  filter_upwards [ae (b i), Lp.coeFn_smul (l i) (b i)] with x h1 h2
  rw [← h1, hb, h2]; rfl

/-- The terms of the trace formula. -/
theorem tr_term (m : ℕ) (i : ι) : Integrable (fun x => (∫ y, kp μ K m x y * b i y ∂μ) * ∫ y, K.k x y * b i y ∂μ) μ
    ∧ ∫ x, (∫ y, kp μ K m x y * b i y ∂μ) * ∫ y, K.k x y * b i y ∂μ ∂μ = l i ^ (m + 2)
    ∧ ∫ x, ‖(∫ y, kp μ K m x y * b i y ∂μ) * ∫ y, K.k x y * b i y ∂μ‖ ∂μ = |l i| ^ (m + 2) := by
  have h := eig_ae μ K ae b hb i
  have e : (fun x => (∫ y, kp μ K m x y * b i y ∂μ) * ∫ y, K.k x y * b i y ∂μ) =ᵐ[μ] fun x => l i ^ (m + 2) * (b i x * b i x) := by
    filter_upwards [h] with x hx
    rw [kp_eig μ K (Lp.memLp _) h, hx]; ring
  have sq : Integrable (fun x => b i x * b i x) μ := (Lp.memLp (b i)).integrable_mul (Lp.memLp (b i))
  have one : ∫ x, b i x * b i x ∂μ = 1 := by
    have := inner_L2 μ (Lp.memLp (b i)) (Lp.memLp (b i))
    rw [Lp.toLp_coeFn, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow] at this
    exact this.symm
  refine ⟨(sq.const_mul _).congr e.symm, ?_, ?_⟩
  · rw [integral_congr_ae e, integral_const_mul, one, mul_one]
  · have e' : ∀ᵐ x ∂μ, ‖(∫ y, kp μ K m x y * b i y ∂μ) * ∫ y, K.k x y * b i y ∂μ‖ = ‖l i ^ (m + 2) * (b i x * b i x)‖ := by
      filter_upwards [e] with x hx; rw [hx]
    rw [integral_congr_ae e', ← abs_pow]
    simp only [norm_mul, Real.norm_eq_abs, abs_mul_abs_self]
    rw [integral_const_mul, one, mul_one]

/-- Parseval for the rows. -/
theorem tr_pars (m : ℕ) (x : X) : HasSum (fun i => (∫ y, kp μ K m x y * b i y ∂μ) * ∫ y, K.k x y * b i y ∂μ) (∫ y, kp μ K m x y * K.k y x ∂μ) := by
  have h := b.hasSum_inner_mul_inner ((memLp_cont μ (kp_row μ K m x)).toLp _) ((memLp_cont μ (K.cont_right x)).toLp _)
  rw [inner_L2] at h
  have e : ∫ y, kp μ K m x y * K.k y x ∂μ = ∫ y, kp μ K m x y * K.k x y ∂μ := integral_congr_ae (.of_forall fun y => by dsimp only; rw [K.symm y x])
  rw [e]
  have E : ∀ i, ⟪(memLp_cont μ (kp_row μ K m x)).toLp _, b i⟫ * ⟪b i, (memLp_cont μ (K.cont_right x)).toLp _⟫ = (∫ y, kp μ K m x y * b i y ∂μ) * ∫ y, K.k x y * b i y ∂μ := fun i => ?_
  · simpa only [E] using h
  congr 1
  · have := inner_L2 μ (memLp_cont μ (kp_row μ K m x)) (Lp.memLp (b i))
    rw [Lp.toLp_coeFn] at this; exact this
  · have := inner_L2 μ (Lp.memLp (b i)) (memLp_cont μ (K.cont_right x))
    rw [Lp.toLp_coeFn] at this; rw [this]
    exact integral_congr_ae (.of_forall fun y => mul_comm _ _)

/-- The squares of the eigenvalues are summable. -/
theorem sq_summable : Summable fun i => l i ^ 2 := by
  have c0 : Continuous fun x => ∫ y, K.k x y * K.k y x ∂μ := by
    have := (kp_cont μ K 1).comp (continuous_id.prodMk continuous_id : Continuous fun x : X => (x, x))
    exact this
  refine summable_of_sum_le (c := ∫ x, ∫ y, K.k x y * K.k y x ∂μ ∂μ) (fun i => sq_nonneg _) fun s => ?_
  have t := fun i => tr_term μ K ae b hb 0 i
  calc ∑ i ∈ s, l i ^ 2 = ∑ i ∈ s, ∫ x, (∫ y, kp μ K 0 x y * b i y ∂μ) * ∫ y, K.k x y * b i y ∂μ ∂μ := sum_congr rfl fun i _ => (t i).2.1.symm
    _ = ∫ x, ∑ i ∈ s, (∫ y, kp μ K 0 x y * b i y ∂μ) * ∫ y, K.k x y * b i y ∂μ ∂μ := (integral_finsetSum _ fun i _ => (t i).1).symm
    _ ≤ _ := integral_mono (integrable_finsetSum _ fun i _ => (t i).1) (int_c μ c0) fun x =>
        sum_le_hasSum s (fun i _ => mul_self_nonneg _) (tr_pars μ K ae b hb 0 x)

/-- **Trace formula.** -/
theorem trace_formula (m : ℕ) : HasSum (fun i => l i ^ (m + 2)) (∫ x, ∫ y, kp μ K m x y * K.k y x ∂μ ∂μ) := by
  haveI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  haveI : Countable ι := countable_on b.orthonormal
  have t := fun i => tr_term μ K ae b hb m i
  have bd : ∀ i, |l i| ≤ ‖T‖ := fun i => by
    have := T.le_opNorm (b i)
    rwa [hb, norm_smul, b.orthonormal.1 i, mul_one, mul_one] at this
  have S : Summable fun i => ∫ x, ‖(∫ y, kp μ K m x y * b i y ∂μ) * ∫ y, K.k x y * b i y ∂μ‖ ∂μ := by
    simp only [(t _).2.2]
    refine ((sq_summable μ K ae b hb).mul_left (‖T‖ ^ m)).of_nonneg_of_le (fun i => by positivity) fun i => ?_
    rw [pow_add, sq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (bd i) m) (sq_nonneg _)
  have H := hasSum_integral_of_summable_integral_norm (fun i => (t i).1) S
  simp only [(t _).2.1] at H
  have e : ∫ x, ∑' i, (∫ y, kp μ K m x y * b i y ∂μ) * ∫ y, K.k x y * b i y ∂μ ∂μ = ∫ x, ∫ y, kp μ K m x y * K.k y x ∂μ ∂μ :=
    integral_congr_ae (.of_forall fun x => (tr_pars μ K ae b hb m x).tsum_eq)
  rw [e] at H; exact H

end tr
end P4
