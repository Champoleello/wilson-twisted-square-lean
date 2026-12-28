import P4Uniform.UOrb
import P4Uniform.ChHaar
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Coordinates on the twisted torus

Link fields split as `a - D t` with `a` transverse and `t` a site field. The splitting is a linear isomorphism, and there
is exactly one translation invariant measure on the transverse fields for which it preserves Lebesgue measure.
-/

open Quaternion Finset MeasureTheory

namespace P4.Tor
variable {n t : ℕ}

/-- Coordinates of site fields and link fields. -/
abbrev V0 (n t : ℕ) := Tx n t × Fin 3 → ℝ
abbrev V1 (n t : ℕ) := Lk n t × Fin 3 → ℝ

/-- Quaternion of a coordinate field. -/
def cq {ι : Type*} (y : ι × Fin 3 → ℝ) (i : ι) : ℍ[ℝ] := iq fun c => y (i, c)

theorem cq_re {ι : Type*} (y : ι × Fin 3 → ℝ) (i : ι) : (cq y i).re = 0 := rfl
theorem cq_add {ι : Type*} (y z : ι × Fin 3 → ℝ) (i : ι) : cq (y + z) i = cq y i + cq z i := iq_add _ _
theorem cq_smul {ι : Type*} (s : ℝ) (y : ι × Fin 3 → ℝ) (i : ι) : cq (s • y) i = s • cq y i := iq_smul _ _
theorem cq_inj {ι : Type*} {y z : ι × Fin 3 → ℝ} (h : ∀ i, cq y i = cq z i) : y = z := by
  funext ⟨i, c⟩
  have := congrArg (co c) (h i)
  unfold cq at this
  rwa [co_iq, co_iq] at this

theorem co_smul' (c : Fin 3) (s : ℝ) (q : ℍ[ℝ]) : co c (s • q) = s * co c q := by fin_cases c <;> simp [co]

variable [NeZero n] [NeZero t]

/-- Site field. -/
noncomputable def f0 : V0 n t →ₗ[ℝ] Fld n t where
  toFun y := WithLp.toLp 2 fun x => cq y x
  map_add' y z := by ext1 x; exact cq_add y z x
  map_smul' s y := by ext1 x; exact cq_smul s y x

/-- Link field. -/
noncomputable def f1 (i : Fin 3) : V1 n t →ₗ[ℝ] Fld n t where
  toFun y := WithLp.toLp 2 fun x => cq y (i, x)
  map_add' y z := by ext1 x; exact cq_add y z (i, x)
  map_smul' s y := by ext1 x; exact cq_smul s y (i, x)

theorem f0_ap (y : V0 n t) (x : Tx n t) : f0 y x = cq y x := rfl
theorem f1_ap (i : Fin 3) (y : V1 n t) (x : Tx n t) : f1 i y x = cq y (i, x) := rfl

/-- Covariant gradient. -/
noncomputable def grL : V0 n t →ₗ[ℝ] V1 n t where
  toFun y p := co p.2 ((Ts sp p.1.1 (f0 y) - f0 y) p.1.2)
  map_add' y z := by
    funext p
    simp only [map_add, Pi.add_apply, ← co_add]
    congr 1
    simp only [PiLp.sub_apply, PiLp.add_apply]; abel
  map_smul' s y := by
    funext p
    simp only [map_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, ← co_smul', ← smul_sub]; rfl

/-- Covariant divergence. -/
noncomputable def dvL : V1 n t →ₗ[ℝ] V0 n t where
  toFun y p := co p.2 ((∑ i, ((Ts sp i).symm (f1 i y) - f1 i y)) p.1)
  map_add' y z := by
    have h : ∑ i, ((Ts sp i).symm (f1 i (y + z)) - f1 i (y + z))
        = ∑ i, ((Ts sp i).symm (f1 i y) - f1 i y) + ∑ i, ((Ts sp i).symm (f1 i z) - f1 i z) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by rw [map_add, map_add]; abel
    funext p
    change co p.2 ((∑ i, ((Ts sp i).symm (f1 i (y + z)) - f1 i (y + z))) p.1) = _
    rw [h, PiLp.add_apply, co_add]; rfl
  map_smul' s y := by
    funext p
    simp only [map_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, ← co_smul', ← smul_sub, ← smul_sum]; rfl

/-- Transverse fields. -/
noncomputable abbrev Wt (n t : ℕ) [NeZero n] [NeZero t] : Submodule ℝ (V1 n t) := LinearMap.ker (dvL (n := n) (t := t))

theorem conj_re {A q : ℍ[ℝ]} (h : q.re = 0) : (A * q * star A).re = 0 := by simp [h]; ring
theorem conj_re' {A q : ℍ[ℝ]} (h : q.re = 0) : (star A * q * A).re = 0 := by simp [h]; ring

theorem Ts_re {f : Fld n t} (h : ∀ x, (f x).re = 0) (i : Fin 3) (x : Tx n t) : (Ts sp i f x).re = 0 := by
  rw [Ts_ap]; exact conj_re (h _)

theorem Ts_symm_re {f : Fld n t} (h : ∀ x, (f x).re = 0) (i : Fin 3) (x : Tx n t) : ((Ts sp i).symm f x).re = 0 := by
  change (star (Ar sp.1 i (x - es i)) * f (x - es i) * Ar sp.1 i (x - es i)).re = 0
  exact conj_re' (h _)

/-- The gradient as a quaternion field. -/
theorem cq_grL (y : V0 n t) (e : Lk n t) : cq (grL y) e = Ts sp e.1 (f0 y) e.2 - cq y e.2 := by
  have : (Ts sp e.1 (f0 y) e.2 - cq y e.2).re = 0 := by
    rw [Quaternion.re_sub, Ts_re (fun x => cq_re y x), cq_re, sub_zero]
  exact iq_co this

/-- Transverse coordinates give transverse quaternion fields. -/
theorem dv_zero (a : Wt n t) : ∑ i, ((Ts sp i).symm (f1 i a.1) - f1 i a.1) = 0 := by
  have h := a.2
  rw [LinearMap.mem_ker] at h
  ext1 x
  have r : ((∑ i, ((Ts sp i).symm (f1 i a.1) - f1 i a.1)) x).re = 0 := by
    rw [Fin.sum_univ_three]
    simp only [PiLp.add_apply, PiLp.sub_apply, Quaternion.re_add, Quaternion.re_sub,
      Ts_symm_re (f := f1 _ a.1) fun x => cq_re a.1 _]
    simp only [f1_ap, cq_re]; ring
  rw [← iq_co r]
  have : (fun c => co c ((∑ i, ((Ts sp i).symm (f1 i a.1) - f1 i a.1)) x)) = fun _ => 0 := by
    funext c; exact congrFun h (x, c)
  rw [this]; ext <;> simp [iq]

/-- The splitting. -/
noncomputable def LamL : (V0 n t × Wt n t) →ₗ[ℝ] V1 n t := (Wt n t).subtype.comp (LinearMap.snd ℝ _ _) - grL.comp (LinearMap.fst ℝ _ _)

theorem LamL_ap (p : V0 n t × Wt n t) : LamL p = p.2.1 - grL p.1 := rfl

open scoped InnerProductSpace in
theorem LamL_inj : Function.Injective (LamL (n := n) (t := t)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨y, a⟩ h
  rw [LamL_ap] at h
  have ha : a.1 = grL y := sub_eq_zero.1 h
  have e : ∀ i, f1 i a.1 = Ts sp i (f0 y) - f0 y := fun i => by
    ext1 x; rw [f1_ap, ha, cq_grL]; rfl
  have z : ∑ i, ‖Ts sp i (f0 y) - f0 y‖ ^ 2 = 0 := by
    have d := congrArg (fun q => ⟪q, f0 y⟫_ℝ) (dv_zero a)
    simp only [inner_zero_left, sum_inner] at d
    rw [← d]
    refine sum_congr rfl fun i _ => ?_
    rw [e, inner_sub_left, ← (Ts sp i).inner_map_map ((Ts sp i).symm _), (Ts sp i).apply_symm_apply, ← inner_sub_right,
      real_inner_self_eq_norm_sq]
  have z' : ∀ i, ‖Ts sp i (f0 y) - f0 y‖ ^ 2 = 0 := fun i =>
    (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 z i (mem_univ i)
  have F := tfour_le sp (f0 y) fun x => cq_re y x
  rw [z' 0, z' 1, add_zero, mul_zero] at F
  have y0 : y = 0 := cq_inj fun x => by
    have p : ‖f0 y x‖ ^ 4 ≤ 0 := (single_le_sum (f := fun x => ‖f0 y x‖ ^ 4) (fun _ _ => by positivity) (mem_univ x)).trans F
    have : ‖f0 y x‖ = 0 := by
      by_contra q
      linarith [pow_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm q)) 4]
    have := norm_eq_zero.1 this
    rw [f0_ap] at this
    rw [this]; ext <;> simp [cq, iq]
  refine Prod.ext y0 (Subtype.ext ?_)
  change a.1 = 0
  rw [ha, y0, map_zero]

theorem LamL_surj : Function.Surjective (LamL (n := n) (t := t)) := by
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 LamL_inj
  refine le_antisymm (LinearMap.finrank_le_finrank_of_injective LamL_inj) ?_
  have r : Module.finrank ℝ (LinearMap.range (dvL (n := n) (t := t))) + Module.finrank ℝ (Wt n t) = Module.finrank ℝ (V1 n t) :=
    LinearMap.finrank_range_add_finrank_ker (dvL (n := n) (t := t))
  have r' := Submodule.finrank_le (LinearMap.range (dvL (n := n) (t := t)))
  rw [Module.finrank_prod]
  omega

/-- The splitting as an isomorphism. -/
noncomputable def Lam : (V0 n t × Wt n t) ≃L[ℝ] V1 n t :=
  (LinearEquiv.ofBijective LamL ⟨LamL_inj, LamL_surj⟩).toContinuousLinearEquiv

theorem Lam_ap (p : V0 n t × Wt n t) : Lam p = p.2.1 - grL p.1 := rfl

/-- **The measure on transverse fields.** -/
theorem exists_mu : ∃ μ : Measure (Wt n t), μ.IsAddHaarMeasure ∧
    MeasurePreserving (Lam (n := n) (t := t)) ((volume : Measure (V0 n t)).prod μ) volume := by
  obtain ⟨m0, h0⟩ : ∃ m0 : Measure (Wt n t), m0 = Measure.addHaar := ⟨_, rfl⟩
  haveI : m0.IsAddHaarMeasure := h0 ▸ inferInstance
  obtain ⟨M, hM⟩ : ∃ M : Measure (V1 n t), M = Measure.map Lam ((volume : Measure (V0 n t)).prod m0) := ⟨_, rfl⟩
  haveI : M.IsAddHaarMeasure := by 
    haveI : ((volume : Measure (V0 n t)).prod m0).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
    rw [hM]; exact Lam.isAddHaarMeasure_map _
  have k := Measure.isAddLeftInvariant_eq_smul (volume : Measure (V1 n t)) M
  obtain ⟨c, hc⟩ : ∃ c, c = Measure.addHaarScalarFactor (volume : Measure (V1 n t)) M := ⟨_, rfl⟩
  rw [← hc] at k
  have c0 : c ≠ 0 := hc ▸ (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne'
  refine ⟨c • m0, Measure.IsAddHaarMeasure.nnreal_smul _ c0, Lam.continuous.measurable, ?_⟩
  rw [Measure.prod_smul_right, Measure.map_smul, ← hM]
  exact k.symm

end P4.Tor
