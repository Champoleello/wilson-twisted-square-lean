import P4Uniform.TCurv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The gauge closest to the reference is transverse

The distance to the reference attains its minimum on the compact gauge group, and there the covariant divergence of
the imaginary part vanishes exactly.
-/

open Quaternion Finset
open scoped InnerProductSpace

namespace P4
variable {n t : ℕ}

/-- Gauge action. -/
noncomputable def ga (h : Tx n t → SU) (U : Fin 3 → Tx n t → SU) (i : Fin 3) (x : Tx n t) : SU := h x * U i x * (h (x + es i))⁻¹

theorem su_inv (x : SU) : ((x⁻¹ : SU) : ℍ[ℝ]) = star (x : ℍ[ℝ]) := by
  rw [Metric.unitSphere.coe_inv]
  refine inv_eq_of_mul_eq_one_right (umul_star (su_norm x))

theorem ga_coe (h : Tx n t → SU) (U : Fin 3 → Tx n t → SU) (i : Fin 3) (x : Tx n t) :
    (ga h U i x : ℍ[ℝ]) = h x * U i x * star (h (x + es i) : ℍ[ℝ]) := by
  unfold ga; rw [Metric.unitSphere.coe_mul, Metric.unitSphere.coe_mul, su_inv]

theorem ga_ga (h k : Tx n t → SU) (U : Fin 3 → Tx n t → SU) : ga h (ga k U) = ga (h * k) U := by
  funext i x; unfold ga; simp only [Pi.mul_apply, mul_inv_rev, mul_assoc]

theorem Fd_ga (h : Tx n t → SU) (U : Fin 3 → Tx n t → SU) (i j : Fin 3) (x : Tx n t) : ‖Fd (ga h U) i j x‖ = ‖Fd U i j x‖ := by
  have e : x + es i + es j = x + es j + es i := add_right_comm _ _ _
  have p : ∀ i j, (ga h U i x : ℍ[ℝ]) * ga h U j (x + es i) = h x * (U i x * U j (x + es i)) * star (h (x + es i + es j) : ℍ[ℝ]) := fun i j => by
    rw [ga_coe, ga_coe]
    calc _ = h x * U i x * (star (h (x + es i) : ℍ[ℝ]) * h (x + es i)) * U j (x + es i) * star (h (x + es i + es j) : ℍ[ℝ]) := by noncomm_ring
      _ = _ := by rw [ustar_mul (su_norm _)]; noncomm_ring
  have : Fd (ga h U) i j x = h x * Fd U i j x * star (h (x + es i + es j) : ℍ[ℝ]) := by
    unfold Fd
    rw [p i j, p j i, ← e, mul_sub, sub_mul]
    congr 1
    rcases eta_sq i j x with q | q <;> rw [q] <;> simp
  rw [this, norm_mul, norm_mul, norm_star, su_norm, su_norm, one_mul, mul_one]

variable [NeZero n] [NeZero t]

theorem St_ga (h : Tx n t → SU) (U : Fin 3 → Tx n t → SU) : St (ga h U) = St U := by
  unfold St; simp only [Fd_ga]

theorem ul_ga (s : TSg) (h : Tx n t → SU) (U : Fin 3 → Tx n t → SU) (i : Fin 3) (x : Tx n t) :
    ul s (ga h U) i x = h x * U i x * star (h (x + es i) : ℍ[ℝ]) * star (Ar s.1 i x) := by
  change (ga h U i x : ℍ[ℝ]) * star (Ar s.1 i x) = _
  rw [ga_coe]

theorem unit_dist {u : ℍ[ℝ]} (hu : ‖u‖ = 1) : ‖u - 1‖ ^ 2 = 2 - 2 * u.re := by
  have a := nsq u
  rw [hu] at a
  rw [nsq]; simp; linarith

theorem Ds_re (s : TSg) (U : Fin 3 → Tx n t → SU) : Ds s U = ∑ i, ∑ x, (2 - 2 * (ul s U i x).re) := by
  unfold Ds; simp only [unit_dist (ul_norm s U _ _)]

theorem exists_min (s : TSg) (U : Fin 3 → Tx n t → SU) : ∃ h : Tx n t → SU, ∀ k, Ds s (ga h U) ≤ Ds s (ga k U) := by
  have c : Continuous fun h : Tx n t → SU => Ds s (ga h U) := by
    unfold Ds
    simp only [ul_ga]
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun x _ => ?_
    have c1 : ∀ y, Continuous fun h : Tx n t → SU => (h y : ℍ[ℝ]) := fun y => continuous_subtype_val.comp (continuous_apply y)
    exact ((((((c1 x).mul continuous_const).mul (continuous_star.comp (c1 _))).mul continuous_const).sub continuous_const).norm).pow 2
  obtain ⟨h, -, hh⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty (α := Tx n t → SU)) c.continuousOn
  exact ⟨h, fun k => hh (Set.mem_univ k)⟩

/-- A curve of unit quaternions with given imaginary velocity. -/
noncomputable def cu (p : ℍ[ℝ]) (r : ℝ) : ℍ[ℝ] := (√(1 + r ^ 2 * ‖p‖ ^ 2))⁻¹ • (1 + r • p)

theorem cu_norm {p : ℍ[ℝ]} (hp : p.re = 0) (r : ℝ) : ‖cu p r‖ = 1 := by
  have a : ‖(1 : ℍ[ℝ]) + r • p‖ ^ 2 = 1 + r ^ 2 * ‖p‖ ^ 2 := by rw [nsq, nsq]; simp [hp]; ring
  unfold cu
  rw [norm_smul, ← a, Real.sqrt_sq (norm_nonneg _), norm_inv, norm_norm, inv_mul_cancel₀]
  intro h
  rw [h] at a
  nlinarith [mul_nonneg (sq_nonneg r) (sq_nonneg ‖p‖)]

theorem cu_zero (p : ℍ[ℝ]) : cu p 0 = 1 := by simp [cu]

theorem cu_deriv (p : ℍ[ℝ]) : HasDerivAt (cu p) p 0 := by
  have a : HasDerivAt (fun r : ℝ => 1 + r ^ 2 * ‖p‖ ^ 2) 0 0 := by
    have := ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖p‖ ^ 2)).const_add 1
    simpa using this
  have b : HasDerivAt (fun r : ℝ => (√(1 + r ^ 2 * ‖p‖ ^ 2))⁻¹) 0 0 := by
    have := (a.sqrt (by simp)).inv (by simp)
    exact this.congr_deriv (by simp)
  have c : HasDerivAt (fun r : ℝ => (1 : ℍ[ℝ]) + r • p) p 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const p).const_add 1
    simpa using this
  have := b.smul c
  exact this.congr_deriv (by simp)

theorem cu_star {p : ℍ[ℝ]} (hp : p.re = 0) (r : ℝ) : star (cu p r) = cu (-p) r := by
  unfold cu
  rw [norm_neg]
  ext <;> simp [hp]

theorem re_inner (p q : ℍ[ℝ]) (hp : p.re = 0) : (p * q).re = -⟪p, q.im⟫_ℝ := by
  rw [Quaternion.inner_def]; simp [hp]

/-- The minimum is transverse. -/
theorem min_div (s : TSg) (U : Fin 3 → Tx n t → SU) (hm : ∀ k, Ds s U ≤ Ds s (ga k U)) :
    ∑ i, ((Ts s i).symm (vl s U i) - vl s U i) = 0 := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Fld n t, φ = ∑ i, ((Ts s i).symm (vl s U i) - vl s U i) := ⟨_, rfl⟩
  have vre : ∀ i x, (vl s U i x).re = 0 := fun i x => by change ((ul s U i x).im).re = 0; simp
  have pre : ∀ x, (φ x).re = 0 := fun x => by
    have e : ∀ i, ((Ts s i).symm (vl s U i) x).re = 0 := fun i => by
      have a : (Ts s i).symm (vl s U i) x = star (Ar s.1 i (x - es i)) * vl s U i (x - es i) * Ar s.1 i (x - es i) := rfl
      have b := vre i (x - es i)
      obtain ⟨w, hw⟩ : ∃ w, w = vl s U i (x - es i) := ⟨_, rfl⟩
      rw [a, ← hw]; rw [← hw] at b
      simp [b]; ring
    rw [hφ, Fin.sum_univ_three]
    simp only [PiLp.add_apply, PiLp.sub_apply, Quaternion.re_add, Quaternion.re_sub, e, vre]
    ring
  obtain ⟨k, hk⟩ : ∃ k : ℝ → Tx n t → SU, k = fun r x => ⟨cu (φ x) r, by rw [mem_sphere_zero_iff_norm]; exact cu_norm (pre x) r⟩ := ⟨_, rfl⟩
  have kc : ∀ r x, (k r x : ℍ[ℝ]) = cu (φ x) r := fun r x => by rw [hk]
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℝ → ℝ, Ψ = fun r => Ds s (ga (k r) U) := ⟨_, rfl⟩
  have mn : IsLocalMin Ψ 0 := by
    refine Filter.Eventually.of_forall fun r => ?_
    have : ga (k 0) U = U := by
      funext i x
      apply Subtype.ext
      rw [ga_coe, kc, kc, cu_zero, cu_zero]; simp
    rw [hΨ]; dsimp only
    rw [this]; exact hm _
  have reD : ∀ {f : ℝ → ℍ[ℝ]} {f' : ℍ[ℝ]}, HasDerivAt f f' 0 → HasDerivAt (fun r => (f r).re) f'.re 0 := fun {f f'} h => by
    have e : ∀ q : ℍ[ℝ], q.re = ⟪(1 : ℍ[ℝ]), q⟫_ℝ := fun q => by rw [Quaternion.inner_def]; simp
    simp only [e]
    have := (hasDerivAt_const (0 : ℝ) (1 : ℍ[ℝ])).inner ℝ h
    simpa using this
  have d1 : ∀ i x, HasDerivAt (fun r => ul s (ga (k r) U) i x) (φ x * ul s U i x - ul s U i x * Ts s i φ x) 0 := fun i x => by
    have e : (fun r => ul s (ga (k r) U) i x) = fun r => cu (φ x) r * U i x * cu (-φ (x + es i)) r * star (Ar s.1 i x) := by
      funext r; rw [ul_ga, kc, kc, cu_star (pre _)]
    rw [e]
    have h1 := (((cu_deriv (φ x)).mul_const (U i x : ℍ[ℝ])).mul (cu_deriv (-φ (x + es i)))).mul_const (star (Ar s.1 i x))
    refine h1.congr_deriv ?_
    rw [cu_zero, cu_zero, Ts_ap, mul_one, one_mul]
    change _ = φ x * ((U i x : ℍ[ℝ]) * star (Ar s.1 i x)) - (U i x : ℍ[ℝ]) * star (Ar s.1 i x) * _
    calc _ = φ x * U i x * star (Ar s.1 i x) - U i x * φ (x + es i) * star (Ar s.1 i x) := by noncomm_ring
      _ = φ x * U i x * star (Ar s.1 i x) - U i x * (star (Ar s.1 i x) * Ar s.1 i x) * φ (x + es i) * star (Ar s.1 i x) := by
          rw [ustar_mul (Ar_norm s.2 i x), mul_one]
      _ = _ := by noncomm_ring
  have d2 : HasDerivAt Ψ (∑ i, ∑ x, -(2 * (φ x * ul s U i x - ul s U i x * Ts s i φ x).re)) 0 := by
    rw [hΨ]
    simp only [Ds_re]
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun x _ => ?_
    exact ((reD (d1 i x)).const_mul 2).const_sub 2
  have z := mn.hasDerivAt_eq_zero d2
  have w : ∀ i, ∑ x, (φ x * ul s U i x - ul s U i x * Ts s i φ x).re = ⟪φ, (Ts s i).symm (vl s U i) - vl s U i⟫_ℝ := fun i => by
    have a : ⟪φ, (Ts s i).symm (vl s U i) - vl s U i⟫_ℝ = ⟪Ts s i φ - φ, vl s U i⟫_ℝ := by
      rw [inner_sub_right, inner_sub_left, ← (Ts s i).inner_map_map φ, (Ts s i).apply_symm_apply]
    rw [a, PiLp.inner_apply]
    refine sum_congr rfl fun x _ => ?_
    have Tre : (Ts s i φ x).re = 0 := by
      rw [Ts_ap]
      have b := pre (x + es i)
      obtain ⟨w, hw⟩ : ∃ w, w = φ (x + es i) := ⟨_, rfl⟩
      rw [← hw] at b ⊢
      simp [b]; ring
    have cm : (ul s U i x * Ts s i φ x).re = (Ts s i φ x * ul s U i x).re := by simp; ring
    rw [Quaternion.re_sub, cm, re_inner _ _ (pre x), re_inner _ _ Tre, PiLp.sub_apply, inner_sub_left]
    change _ = ⟪Ts s i φ x, (ul s U i x).im⟫_ℝ - ⟪φ x, (ul s U i x).im⟫_ℝ
    ring
  have f : ⟪φ, φ⟫_ℝ = 0 := by
    conv_lhs => arg 3; rw [hφ]
    rw [inner_sum]
    simp only [← w]
    simp only [sum_neg_distrib, ← mul_sum] at z
    linarith
  rw [← hφ]
  exact inner_self_eq_zero.1 f

/-- **Transverse gauge on the twisted torus**, given a gauge which is close to the reference in `ℓ²`. -/
theorem trans_gauge (s : TSg) (U : Fin 3 → Tx n t → SU) (h0 : Tx n t → SU) (hD : Ds s (ga h0 U) ≤ 1 / 400) :
    ∃ h : Tx n t → SU, Ds s (ga h U) ≤ Ds s (ga h0 U) ∧
      ∑ i, ((Ts s i).symm (vl s (ga h U) i) - vl s (ga h U) i) = 0 ∧
      ∑ i, ∑ j, ‖Ts s i (vl s (ga h U) j) - vl s (ga h U) j‖ ^ 2 ≤ 8 * St U := by
  obtain ⟨h, hh⟩ := exists_min s U
  have d := min_div s (ga h U) fun k => by rw [ga_ga]; exact hh _
  have a := apriori s (ga h U) ((hh h0).trans hD) d
  rw [St_ga] at a
  exact ⟨h, hh h0, d, a⟩

end P4
