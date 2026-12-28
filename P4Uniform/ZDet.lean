import P4Uniform.ZDft
import P4Uniform.ZGau
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The Gaussian normalization as a determinant
-/

open Quaternion Finset MeasureTheory ENNReal
set_option linter.unusedSectionVars false

namespace P4.Tor

section gen
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- One dimensional Gaussian mass. -/
noncomputable def g1 (β : ℝ) : ℝ≥0∞ := ∫⁻ r : ℝ, ENNReal.ofReal (Real.exp (-(β * r ^ 2) / 2))

theorem g1_eq {β : ℝ} (hβ : 0 < β) : g1 β = ENNReal.ofReal (√(2 * Real.pi / β)) := by
  have e : ∀ r : ℝ, Real.exp (-(β * r ^ 2) / 2) = Real.exp (-(β / 2) * r ^ 2) := fun r => by congr 1; ring
  unfold g1
  simp only [e]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq (by positivity)) (Filter.Eventually.of_forall fun r => (Real.exp_pos _).le), integral_gaussian]
  congr 2; field_simp

theorem gauss_pi (β : ℝ) : ∫⁻ x : ι → ℝ, ENNReal.ofReal (Real.exp (-(β * ∑ i, x i ^ 2) / 2)) = g1 β ^ Fintype.card ι := by
  have e : ∀ x : ι → ℝ, ENNReal.ofReal (Real.exp (-(β * ∑ i, x i ^ 2) / 2)) = ∏ i, ENNReal.ofReal (Real.exp (-(β * x i ^ 2) / 2)) := fun x => by
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le, ← Real.exp_sum]
    congr 2; rw [mul_sum, ← sum_neg_distrib, sum_div]
  simp only [e]
  rw [volume_pi, lintegral_pi_prod (volume : Measure ℝ) (f := fun _ r => ENNReal.ofReal (Real.exp (-(β * r ^ 2) / 2))) fun _ => by fun_prop]
  rw [prod_const, card_univ]; rfl

/-- Gaussian integral of a square of a linear map. -/
theorem gauss_lin (β : ℝ) (B : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (hB : LinearMap.det B ≠ 0) :
    ∫⁻ x : ι → ℝ, ENNReal.ofReal (Real.exp (-(β * ∑ i, B x i ^ 2) / 2)) = ENNReal.ofReal |(LinearMap.det B)⁻¹| * g1 β ^ Fintype.card ι := by
  have m : Measurable fun y : ι → ℝ => ENNReal.ofReal (Real.exp (-(β * ∑ i, y i ^ 2) / 2)) := by fun_prop
  have mB : Measurable B := B.continuous_of_finiteDimensional.measurable
  rw [← lintegral_map (f := fun y : ι → ℝ => ENNReal.ofReal (Real.exp (-(β * ∑ i, y i ^ 2) / 2))) m mB,
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hB, lintegral_smul_measure, gauss_pi, smul_eq_mul]

theorem psd_sq {M : Matrix ι ι ℝ} (H : M.PosSemidef) : ∃ B : Matrix ι ι ℝ, M = B.conjTranspose * B := by
  open scoped MatrixOrder in
  exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mp H.nonneg

/-- A positive definite form is a square. -/
theorem exists_root (A : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (s : ∀ x y, ∑ i, x i * A y i = ∑ i, y i * A x i) (p : ∀ x, 0 ≤ ∑ i, x i * A x i) :
    ∃ B : (ι → ℝ) →ₗ[ℝ] (ι → ℝ), LinearMap.det B ^ 2 = LinearMap.det A ∧ ∀ x, ∑ i, B x i ^ 2 = ∑ i, x i * A x i := by
  obtain ⟨M, hM⟩ : ∃ M, M = LinearMap.toMatrix' A := ⟨_, rfl⟩
  have hA : ∀ x, M.mulVec x = A x := fun x => by rw [hM, LinearMap.toMatrix'_mulVec]
  have H : M.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · ext i j
      have := s (Pi.single i 1) (Pi.single j 1)
      simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true] at this
      rw [Matrix.conjTranspose_apply, hM, LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply]
      exact this.symm
    · rw [hA]; exact p x
  obtain ⟨B, hB⟩ : ∃ B : Matrix ι ι ℝ, M = B.conjTranspose * B := psd_sq H
  refine ⟨Matrix.toLin' B, ?_, fun x => ?_⟩
  · rw [LinearMap.det_toLin', ← LinearMap.det_toMatrix' A, ← hM, hB, Matrix.det_mul, Matrix.det_conjTranspose]; simp [sq]
  · have : ∑ i, x i * A x i = dotProduct x (M.mulVec x) := by rw [hA]; rfl
    rw [this, hB, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose]
    simp [dotProduct, sq]

/-- Several copies of maps acting on blocks. -/
theorem exists_blocks {κ : Type} [Fintype κ] [DecidableEq κ] (B : κ → (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) :
    ∃ C : (ι × κ → ℝ) →ₗ[ℝ] (ι × κ → ℝ), LinearMap.det C = ∏ k, LinearMap.det (B k) ∧ ∀ x i k, C x (i, k) = B k (fun i => x (i, k)) i := by
  refine ⟨Matrix.toLin' (Matrix.blockDiagonal fun k => LinearMap.toMatrix' (B k)), ?_, fun x i k => ?_⟩
  · rw [LinearMap.det_toLin', Matrix.det_blockDiagonal]; exact prod_congr rfl fun k _ => LinearMap.det_toMatrix' _
  · rw [Matrix.toLin'_apply, ← LinearMap.toMatrix'_mulVec (B k)]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.blockDiagonal_apply, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]

end gen

variable {n t : ℕ} [NeZero n] [NeZero t]

theorem sc_comm (i j c : Fin 3) (h : i ≠ j) (x : Tx n t) : sc i c (x + es j) = sc i c x := by
  obtain ⟨a, b, z⟩ := x
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | simp [sc, es]

theorem Dc_comm (i j c : Fin 3) (φ : Tx n t → ℝ) (x : Tx n t) : Dc i c (Dc j c φ) x = Dc j c (Dc i c φ) x := by
  by_cases h : i = j
  · rw [h]
  unfold Dc
  rw [sc_comm i j c h, sc_comm j i c (Ne.symm h), add_right_comm x (es i) (es j)]; ring

theorem lpc_Dc (j c : Fin 3) (φ : Tx n t → ℝ) : lpc c (Dc j c φ) = Dc j c (lpc c φ) := by
  funext x
  have e : ∀ (ψ : Tx n t → ℝ) (x : Tx n t), lpc c ψ x = ∑ i, (sc i c (x - es i) * Dc i c ψ (x - es i) - Dc i c ψ x) := fun ψ x => rfl
  rw [e]
  unfold Dc
  rw [e, e, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i = j
  · subst h
    unfold Dc
    rw [sub_add_cancel, add_sub_cancel_right]
    have a := sc_sq i c x
    have b := sc_sq i c (x - es i)
    linear_combination (φ (x + es i)  * sc i c x) * b - (φ (x + es i) * sc i c x) * a + φ x * (a - b)
  · have a1 := sc_comm i j c h (x - es i)
    have a2 := sc_comm j i c (Ne.symm h) (x - es i)
    have a3 := sc_comm i j c h x
    have a4 := sc_comm j i c (Ne.symm h) x
    rw [sub_add_cancel] at a2
    rw [sub_add_eq_add_sub] at a1
    unfold Dc
    rw [sub_add_cancel, sub_add_cancel, a1, a3, a4, ← a2, add_right_comm x (es i) (es j), sub_add_eq_add_sub]; ring

theorem lpc_symm (c : Fin 3) (φ ψ : Tx n t → ℝ) : ∑ x, φ x * lpc c ψ x = ∑ x, ψ x * lpc c φ x := by
  change ∑ x, φ x * dvc c (grc c ψ) x = ∑ x, ψ x * dvc c (grc c φ) x
  rw [adj_c, adj_c]; exact sum_congr rfl fun _ _ => mul_comm _ _

theorem Ec_lpc (c : Fin 3) (φ : Tx n t → ℝ) : Ec c φ = ∑ x, φ x * lpc c φ x := (Ec_grc c φ).symm

/-- Orthogonal splitting of the energy. -/
theorem El_split (c : Fin 3) (w : Lk n t → ℝ) (hw : dvc c w = 0) (φ : Tx n t → ℝ) :
    El c (w - grc c φ) = El c w + ∑ x, lpc c φ x ^ 2 := by
  have g : ∀ u : Lk n t → ℝ, ∑ j, ∑ x, u (j, x) * lpc c (Dc j c φ) x = ∑ x, lpc c φ x * dvc c u x := fun u => by
    rw [adj_c, Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => sum_congr rfl fun x _ => ?_
    rw [lpc_Dc]; exact mul_comm _ _
  have a := g w
  have b := g (grc c φ)
  rw [hw] at a
  simp only [Pi.zero_apply, mul_zero, sum_const_zero] at a
  have e : ∀ j, Ec c (fun x => (w - grc c φ) (j, x)) = Ec c (fun x => w (j, x)) - 2 * ∑ x, w (j, x) * lpc c (Dc j c φ) x + ∑ x, grc c φ (j, x) * lpc c (Dc j c φ) x := fun j => by
    have l : lpc c (fun x => (w - grc c φ) (j, x)) = lpc c (fun x => w (j, x)) - lpc c (Dc j c φ) := by
      rw [← map_sub]; rfl
    have s := lpc_symm c (Dc j c φ) fun x => w (j, x)
    rw [Ec_lpc, Ec_lpc, l]
    have : ∀ x, (w - grc c φ) (j, x) * (lpc c (fun x => w (j, x)) - lpc c (Dc j c φ)) x = w (j, x) * lpc c (fun x => w (j, x)) x - w (j, x) * lpc c (Dc j c φ) x - Dc j c φ x * lpc c (fun x => w (j, x)) x + grc c φ (j, x) * lpc c (Dc j c φ) x := fun x => by
      change (w (j, x) - Dc j c φ x) * (lpc c (fun x => w (j, x)) x - lpc c (Dc j c φ) x) = _ + Dc j c φ x * _
      ring
    simp only [this, sum_add_distrib, sum_sub_distrib]
    rw [s]; ring
  unfold El
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [a, b, mul_zero, sub_zero]
  congr 1
  exact sum_congr rfl fun x _ => (sq _).symm

theorem grL_col (y : V0 n t) (e : Lk n t) (c : Fin 3) : grL y (e, c) = grc c (fun x => y (x, c)) e := by
  change co c ((Ts sp e.1 (f0 y) - f0 y) e.2) = sc e.1 c e.2 * y (e.2 + es e.1, c) - y (e.2, c)
  rw [PiLp.sub_apply, co_sub, co_Ts, f0_ap, f0_ap]
  unfold cq; rw [co_iq, co_iq]

/-- The energy of all links in the split coordinates. -/
theorem Kn_Lam (p : V0 n t × Wt n t) : ∑ c, El c (fun e => Lam p (e, c)) = Kn (fa p.2) + ∑ c, ∑ x, lpc c (fun x => p.1 (x, c)) x ^ 2 := by
  have h : Kn (fa p.2) = ∑ c, El c fun e => p.2.1 (e, c) := Kn_col p.2.1
  rw [h, ← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  rw [← El_split c _ (LinearMap.mem_ker.1 ((mem_Wt p.2.1).1 p.2.2 c))]
  congr 1
  funext e
  rw [Lam_ap, Pi.sub_apply, grL_col]; rfl

/-- Determinant of the Laplacian. -/
noncomputable def dt (n t : ℕ) [NeZero n] [NeZero t] : ℝ := ∏ c, LinearMap.det (lpc (n := n) (t := t) c)

/-- **The Gaussian normalization.** -/
theorem ZW_det (μ : Measure (Wt n t)) [μ.IsAddHaarMeasure] (hμ : MeasurePreserving (Lam (n := n) (t := t)) ((volume : Measure (V0 n t)).prod μ) volume)
    {β : ℝ} (hβ : 0 < β) : ZW μ β = ENNReal.ofReal (√(dt n t))⁻¹ * g1 β ^ (6 * Fintype.card (Tx n t)) := by
  have R := fun c : Fin 3 => exists_root (lpc (n := n) (t := t) c) (lpc_symm c) fun x => by rw [← Ec_lpc]; exact Ec_nonneg _ _
  choose B hB1 hB2 using R
  have d0 : ∀ c, 0 < LinearMap.det (lpc (n := n) (t := t) c) := fun c => by
    have u : LinearMap.det (lpc (n := n) (t := t) c) ≠ 0 := fun h =>
      (LinearMap.bot_lt_ker_of_det_eq_zero h).ne' (LinearMap.ker_eq_bot.2 (lpc_inj c))
    rw [← hB1] at u ⊢; positivity
  have b0 : ∀ c, LinearMap.det (B c) ≠ 0 := fun c h => (d0 c).ne' (by rw [← hB1, h]; norm_num)
  have D0 : 0 < dt n t := prod_pos fun c _ => d0 c
  obtain ⟨L, hL, hL2⟩ := exists_blocks fun c : Fin 3 => lpc (n := n) (t := t) c
  obtain ⟨C, hC, hC2⟩ := exists_blocks fun k : Fin 3 × Fin 3 => B k.2
  obtain ⟨e, he⟩ : ∃ e : (Tx n t × (Fin 3 × Fin 3) → ℝ) ≃ₗ[ℝ] V1 n t, ∀ f j x c, e f ((j, x), c) = f (x, (j, c)) :=
    ⟨LinearEquiv.funCongrLeft ℝ ℝ (⟨fun q => (q.1.2, (q.1.1, q.2)), fun q => ((q.2.1, q.1), q.2.2), fun _ => rfl, fun _ => rfl⟩ : Lk n t × Fin 3 ≃ Tx n t × (Fin 3 × Fin 3)),
      fun f j x c => rfl⟩
  have he' : ∀ v j x c, e.symm v (x, (j, c)) = v ((j, x), c) := fun v j x c => by rw [← he (e.symm v), e.apply_symm_apply]
  obtain ⟨C1, hC1⟩ : ∃ C1 : V1 n t →ₗ[ℝ] V1 n t, C1 = (e : _ →ₗ[ℝ] V1 n t) ∘ₗ C ∘ₗ (e.symm : V1 n t →ₗ[ℝ] _) := ⟨_, rfl⟩
  have dC : LinearMap.det C1 = ∏ c, LinearMap.det (B c) ^ 3 := by
    rw [hC1, LinearMap.det_conj, hC, Fintype.prod_prod_type, prod_comm]
    exact prod_congr rfl fun c _ => by simp
  have sq1 : (∏ c, LinearMap.det (B c) ^ 3) ^ 2 = dt n t ^ 3 := by
    rw [← prod_pow]; unfold dt; rw [← prod_pow]
    exact prod_congr rfl fun c _ => by rw [← hB1]; ring
  have E1 : ∀ v : V1 n t, ∑ q, C1 v q ^ 2 = ∑ c, El c fun e => v (e, c) := fun v => by
    rw [Fintype.sum_prod_type_right]
    refine sum_congr rfl fun c _ => ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    rw [Ec_lpc, ← hB2]
    refine sum_congr rfl fun x _ => ?_
    have : C1 v ((j, x), c) = B c (fun x => v ((j, x), c)) x := by
      rw [hC1]
      change e (C (e.symm v)) ((j, x), c) = _
      rw [he, hC2]; simp only [he']
    rw [this]
  have E2 : ∀ y : V0 n t, ∑ q, L y q ^ 2 = ∑ c, ∑ x, lpc c (fun x => y (x, c)) x ^ 2 := fun y => by
    rw [Fintype.sum_prod_type_right]
    exact sum_congr rfl fun c _ => sum_congr rfl fun x _ => by rw [hL2]
  have G1 := gauss_lin β C1 (by rw [dC]; exact prod_ne_zero_iff.2 fun c _ => pow_ne_zero _ (b0 c))
  have G2 := gauss_lin β L (by rw [hL]; exact D0.ne')
  have m1 : Measurable fun v : V1 n t => ENNReal.ofReal (Real.exp (-(β * ∑ i, C1 v i ^ 2) / 2)) := by
    have : Measurable C1 := C1.continuous_of_finiteDimensional.measurable
    fun_prop
  have m2 : Measurable fun v : V0 n t => ENNReal.ofReal (Real.exp (-(β * ∑ i, L v i ^ 2) / 2)) := by
    have : Measurable L := L.continuous_of_finiteDimensional.measurable
    fun_prop
  rw [← hμ.lintegral_comp m1] at G1
  have F : ∀ p : V0 n t × Wt n t, ENNReal.ofReal (Real.exp (-(β * ∑ i, C1 (Lam p) i ^ 2) / 2)) = ENNReal.ofReal (Real.exp (-(β * ∑ i, L p.1 i ^ 2) / 2)) * ENNReal.ofReal (wg β p.2) := fun p => by
    rw [E1, Kn_Lam, E2, ← ENNReal.ofReal_mul (Real.exp_pos _).le, wg, ← Real.exp_add]
    congr 2; ring
  simp only [F] at G1
  rw [lintegral_prod_mul m2.aemeasurable (wg_meas β).ennreal_ofReal.aemeasurable, G2, dC, hL] at G1
  change _ * ZW μ β = _ at G1
  have g0 : g1 β ≠ 0 := by rw [g1_eq hβ]; exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have gt : g1 β ≠ ⊤ := by rw [g1_eq hβ]; exact ENNReal.ofReal_ne_top
  have aP : |(∏ c, LinearMap.det (B c) ^ 3)⁻¹| = (dt n t)⁻¹ * (√(dt n t))⁻¹ := by
    have r0 := Real.sqrt_pos.2 D0
    have q : |∏ c, LinearMap.det (B c) ^ 3| = dt n t * √(dt n t) := by
      rw [← Real.sqrt_sq_eq_abs, sq1, show dt n t ^ 3 = dt n t ^ 2 * dt n t by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq D0.le]
    rw [abs_inv, q, mul_inv]
  have aD : |(∏ c, LinearMap.det (lpc (n := n) (t := t) c))⁻¹| = (dt n t)⁻¹ := abs_of_pos (inv_pos.2 D0)
  have k1 : Fintype.card (Lk n t × Fin 3) = Fintype.card (Tx n t × Fin 3) + 6 * Fintype.card (Tx n t) := by
    simp only [Fintype.card_prod, Fintype.card_fin]; ring
  rw [aP, aD, ENNReal.ofReal_mul (inv_pos.2 D0).le, k1, pow_add] at G1
  have x0 : ENNReal.ofReal (dt n t)⁻¹ * g1 β ^ Fintype.card (Tx n t × Fin 3) ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.2 (inv_pos.2 D0)).ne' (pow_ne_zero _ g0)
  have xt : ENNReal.ofReal (dt n t)⁻¹ * g1 β ^ Fintype.card (Tx n t × Fin 3) ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top gt)
  refine (ENNReal.mul_right_inj x0 xt).1 (G1.trans ?_)
  ring

end P4.Tor
