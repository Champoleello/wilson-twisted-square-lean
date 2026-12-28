import P4Uniform.ZDet
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# Product over the time momenta: free levels
-/

open Finset MeasureTheory ENNReal
set_option linter.unusedSectionVars false

namespace P4.Tor
variable {n t : ℕ} [NeZero n] [NeZero t]

theorem prod_ze (s : ℂ) : ∏ k : ZMod t, (s - ze t 0 k) = s ^ t - 1 := by
  have t0 := NeZero.ne t
  have P := Complex.isPrimitiveRoot_exp t t0
  have e : ∀ k : ZMod t, ze t 0 k = Complex.exp (2 * Real.pi * Complex.I / t) ^ k.val := fun k => by
    unfold ze; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have inj : Function.Injective (ze t 0) := fun a b h => by
    rw [e, e] at h
    exact ZMod.val_injective t (P.pow_inj (ZMod.val_lt a) (ZMod.val_lt b) h)
  have im : univ.image (ze t 0) = Polynomial.nthRootsFinset t (1 : ℂ) := by
    refine eq_of_subset_of_card_le (fun z hz => ?_) ?_
    · obtain ⟨k, -, rfl⟩ := mem_image.1 hz
      rw [Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero t0), ze_pow]; simp
    · rw [P.card_nthRootsFinset, card_image_of_injective _ inj, card_univ, ZMod.card]
  have M : (Polynomial.X ^ t - Polynomial.C (1 : ℂ)).Monic := Polynomial.monic_X_pow_sub_C 1 t0
  have R : (Polynomial.X ^ t - Polynomial.C (1 : ℂ)).roots = (univ.image (ze t 0)).val := by
    rw [im, Polynomial.nthRootsFinset_def, Multiset.toFinset_val, P.nthRoots_one_nodup.dedup]; rfl
  have h := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq M (by
    rw [R, Polynomial.natDegree_X_pow_sub_C]; change (univ.image (ze t 0)).card = t
    rw [card_image_of_injective _ inj, card_univ, ZMod.card])
  rw [R] at h
  replace h : ∏ z ∈ univ.image (ze t 0), (Polynomial.X - Polynomial.C z) = _ := h
  replace h := (congrArg (Polynomial.eval s) h).symm
  rw [prod_image fun a _ b _ h => inj h, Polynomial.eval_prod] at h
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at h
  exact h.symm

/-- Squared spatial momentum. -/
noncomputable def ms (c : Fin 3) (p : ZMod n × ZMod n) : ℝ := ‖1 - ze n (th c 0) p.1‖ ^ 2 + ‖1 - ze n (th c 1) p.2‖ ^ 2

/-- Free frequency. -/
noncomputable def om (c : Fin 3) (p : ZMod n × ZMod n) : ℝ := 2 * Real.arsinh (√(ms c p) / 2)

theorem ms_nonneg (c : Fin 3) (p : ZMod n × ZMod n) : 0 ≤ ms c p := by unfold ms; positivity

theorem om_exp (c : Fin 3) (p : ZMod n × ZMod n) : Real.exp (om c p) + (Real.exp (om c p))⁻¹ = 2 + ms c p := by
  have h : Real.sinh (Real.arsinh (√(ms c p) / 2)) = √(ms c p) / 2 := Real.sinh_arsinh _
  rw [Real.sinh_eq] at h
  have q := Real.sq_sqrt (ms_nonneg c p)
  unfold om
  have a : Real.exp (2 * Real.arsinh (√(ms c p) / 2)) = Real.exp (Real.arsinh (√(ms c p) / 2)) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have b : (Real.exp (2 * Real.arsinh (√(ms c p) / 2)))⁻¹ = Real.exp (-Real.arsinh (√(ms c p) / 2)) ^ 2 := by rw [← Real.exp_neg, ← Real.exp_nat_mul]; norm_num
  have d : Real.exp (Real.arsinh (√(ms c p) / 2)) * Real.exp (-Real.arsinh (√(ms c p) / 2)) = 1 := by rw [← Real.exp_add]; simp
  rw [b, a]
  have q' := q
  have h' : √(ms c p) = Real.exp (Real.arsinh (√(ms c p) / 2)) - Real.exp (-Real.arsinh (√(ms c p) / 2)) := by linarith
  generalize Real.exp (Real.arsinh (√(ms c p) / 2)) = x at *
  generalize Real.exp (-Real.arsinh (√(ms c p) / 2)) = y at *
  rw [h'] at q'; linear_combination q' + 2 * d

theorem om_nonneg (c : Fin 3) (p : ZMod n × ZMod n) : 0 ≤ om c p :=
  mul_nonneg zero_le_two (Real.arsinh_nonneg_iff.2 (by positivity))

theorem mu_ms (c : Fin 3) (a b : ZMod n) (k : ZMod t) : mu c ((a, b, k) : Tx n t) = (Real.exp (om c (a, b)))⁻¹ * ‖(Real.exp (om c (a, b)) : ℂ) - ze t 0 k‖ ^ 2 := by
  have h := om_exp c (a, b)
  have e : mu c ((a, b, k) : Tx n t) = ms c (a, b) + ‖1 - ze t 0 k‖ ^ 2 := by unfold mu; rw [Fin.sum_univ_three]; rfl
  have z := ze_norm 0 k
  rw [e]
  have x0 := Real.exp_pos (om c (a, b))
  generalize Real.exp (om c (a, b)) = x at *
  generalize ze t 0 k = w at *
  have n1 : ‖1 - w‖ ^ 2 = (1 - w).re * (1 - w).re + (1 - w).im * (1 - w).im := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have n2 : ‖(x : ℂ) - w‖ ^ 2 = ((x : ℂ) - w).re * ((x : ℂ) - w).re + ((x : ℂ) - w).im * ((x : ℂ) - w).im := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rw [n1, n2]
  have z' : w.re * w.re + w.im * w.im = 1 := by rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, z]; norm_num
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
  have i : x⁻¹ * x = 1 := inv_mul_cancel₀ x0.ne'
  linear_combination (-1) * h + (1 - x⁻¹) * z' + (2 * w.re - x) * i

/-- Product over the time momenta. -/
theorem prod_mu (c : Fin 3) (a b : ZMod n) : ∏ k : ZMod t, mu c ((a, b, k) : Tx n t) = Real.exp (om c (a, b) * t) * (1 - Real.exp (-(om c (a, b) * t))) ^ 2 := by
  simp only [mu_ms]
  rw [prod_mul_distrib, prod_const, card_univ, ZMod.card, prod_pow, ← norm_prod, prod_ze]
  have h1 : (Real.exp (om c (a, b)) : ℂ) ^ t - 1 = ((Real.exp (om c (a, b) * t) - 1 : ℝ) : ℂ) := by
    rw [mul_comm _ (t : ℝ), Real.exp_nat_mul]; push_cast; ring
  rw [h1, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, ← Real.exp_nat_mul, mul_comm (t : ℝ), Real.exp_neg]
  have := (Real.exp_pos (om c (a, b) * t)).ne'
  field_simp

theorem dt_eq : dt n t = ∏ c, ∏ p : ZMod n × ZMod n, (Real.exp (om c p * t) * (1 - Real.exp (-(om c p * t))) ^ 2) := by
  unfold dt
  refine prod_congr rfl fun c _ => ?_
  rw [det_lpc, Fintype.prod_prod_type, Fintype.prod_prod_type]
  refine prod_congr rfl fun a _ => ?_
  rw [Fintype.prod_prod_type]
  exact prod_congr rfl fun b _ => prod_mu c a b

/-- Zero point factor. -/
noncomputable def zp (n : ℕ) [NeZero n] : ℝ := ∏ c, ∏ p : ZMod n × ZMod n, Real.exp (-(om c p / 2))

theorem prod_inv0 {ι : Type*} (s : Finset ι) (f : ι → ℝ) : (∏ i ∈ s, f i)⁻¹ = ∏ i ∈ s, (f i)⁻¹ :=
  map_prod (invMonoidWithZeroHom : ℝ →*₀ ℝ) f s

theorem dt_sqrt : (√(dt n t))⁻¹ = zp n ^ t * ∏ c, ∏ p : ZMod n × ZMod n, (1 - Real.exp (-(om c p * t)))⁻¹ := by
  have e : dt n t = (∏ c, ∏ p : ZMod n × ZMod n, (Real.exp (om c p / 2 * t) * (1 - Real.exp (-(om c p * t))))) ^ 2 := by
    rw [dt_eq, ← prod_pow]; refine prod_congr rfl fun c _ => ?_
    rw [← prod_pow]; refine prod_congr rfl fun p _ => ?_
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  have nn : 0 ≤ ∏ c, ∏ p : ZMod n × ZMod n, (Real.exp (om c p / 2 * t) * (1 - Real.exp (-(om c p * t)))) :=
    prod_nonneg fun c _ => prod_nonneg fun p _ => mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (om_nonneg c p) (Nat.cast_nonneg t)))))
  rw [e, Real.sqrt_sq nn, prod_inv0]
  unfold zp
  rw [← prod_pow, ← prod_mul_distrib]
  refine prod_congr rfl fun c _ => ?_
  rw [prod_inv0, ← prod_pow, ← prod_mul_distrib]
  refine prod_congr rfl fun p _ => ?_
  rw [mul_inv, ← Real.exp_neg, ← Real.exp_nat_mul]; congr 2; ring

/-- Free vacuum factor. -/
noncomputable def L0 (n : ℕ) [NeZero n] (β : ℝ) : ℝ := (jg 1 ^ 2 * √(2 * Real.pi / β) ^ 6) ^ (n * n) * zp n

/-- Free partition function. -/
noncomputable def ZF (n t : ℕ) [NeZero n] : ℝ := ∏ c, ∏ p : ZMod n × ZMod n, (1 - Real.exp (-(om c p * t)))⁻¹

/-- **Free partition function in the time direction.** -/
theorem ZW_free (μ : Measure (Wt n t)) [μ.IsAddHaarMeasure] (hμ : MeasurePreserving (Lam (n := n) (t := t)) ((volume : Measure (V0 n t)).prod μ) volume)
    {β : ℝ} (hβ : 0 < β) : ENNReal.ofReal (jg 1 ^ (2 * Fintype.card (Tx n t))) * ZW μ β = ENNReal.ofReal (L0 n β ^ t * ZF n t) := by
  have j0 : 0 ≤ jg 1 := Tor.jg_pos.le
  rw [ZW_det μ hμ hβ, g1_eq hβ, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul (inv_nonneg.2 (Real.sqrt_nonneg _)),
    ← ENNReal.ofReal_mul (pow_nonneg j0 _), dt_sqrt]
  congr 1
  have c : Fintype.card (Tx n t) = n * n * t := by simp only [Fintype.card_prod, ZMod.card]; ring
  rw [c]; unfold L0 ZF
  rw [mul_pow, ← pow_mul, mul_pow, ← pow_mul, ← pow_mul]; ring

end P4.Tor
