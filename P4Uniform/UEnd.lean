import P4Uniform.UFac

/-!
# The exact factor in the original link variables, and the normalisation of the chart

`U = u A` are the links themselves. The gauge action is the usual one. The Jacobian factor is one at the reference.
-/

open Quaternion Finset MeasureTheory ENNReal

namespace P4.Tor
variable {n t : ℕ} [NeZero n] [NeZero t]

/-- The usual gauge action on the links. -/
noncomputable def gU (h : Tx n t → SU2) (U : Lk n t → SU2) : Lk n t → SU2 := fun e => h e.2 * U e * (h (e.2 + es e.1))⁻¹

/-- Links from relative links. -/
noncomputable def rb (u : Lk n t → SU2) : Lk n t → SU2 := fun e => u e * As sp e.1 e.2

/-- Relative links from links. -/
noncomputable def rc (U : Lk n t → SU2) : Lk n t → SU2 := fun e => 1 * U e * (As sp e.1 e.2)⁻¹

theorem rb_rc (U : Lk n t → SU2) : rb (rc U) = U := by funext e; unfold rb rc; group
theorem rc_rb (u : Lk n t → SU2) : rc (rb u) = u := by funext e; unfold rb rc; group

theorem gU_rb (h : Tx n t → SU2) (u : Lk n t → SU2) : gU h (rb u) = rb (ug h u) := by
  funext e; unfold gU rb ug sh; group

theorem fl_rb (u : Lk n t → SU2) : fl (rb u) = rb (fl u) := by
  funext e; unfold fl rb; group

/-- Links gauge equivalent to an admissible transverse field around one of the two flat references. -/
def Ns (D : Set (Wt n t)) : Set (Lk n t → SU2) :=
  {U | ∃ k : Tx n t → SU2, ∃ a ∈ D, gU k U = rb (QQ 1 a.1) ∨ gU k U = fl (rb (QQ 1 a.1))}

theorem Ns_eq (D : Set (Wt n t)) : Ns D = rc ⁻¹' (Su D ∪ fl ⁻¹' Su D) := by
  ext U
  obtain ⟨u, rfl⟩ : ∃ u, U = rb u := ⟨rc U, (rb_rc U).symm⟩
  have inj : ∀ v w : Lk n t → SU2, rb v = rb w ↔ v = w := fun v w =>
    ⟨fun h => by rw [← rc_rb v, h, rc_rb], fun h => by rw [h]⟩
  have two : ∀ v w : Lk n t → SU2, v = fl w ↔ fl v = w := fun v w =>
    ⟨fun h => by rw [h, fl_fl], fun h => by rw [← h, fl_fl]⟩
  change (∃ k : Tx n t → SU2, ∃ a ∈ D, gU k (rb u) = rb (QQ 1 a.1) ∨ gU k (rb u) = fl (rb (QQ 1 a.1))) ↔ rc (rb u) ∈ Su D ∪ fl ⁻¹' Su D
  rw [rc_rb]
  simp only [gU_rb, fl_rb, inj, two, ← ug_fl]
  constructor
  · rintro ⟨k, a, ha, h | h⟩
    · exact Or.inl ⟨k, a, ha, h⟩
    · exact Or.inr ⟨k, a, ha, h⟩
  · rintro (⟨k, a, ha, h⟩ | ⟨k, a, ha, h⟩)
    · exact ⟨k, a, ha, Or.inl h⟩
    · exact ⟨k, a, ha, Or.inr h⟩

/-- **Exact gauge fixing on the twisted torus.** For a gauge invariant function `F` that is also invariant under the central
flip, the Haar integral over the configurations equivalent to admissible transverse fields equals the integral over
these fields, with no factor and no error term beyond the density of Haar measure at the trivial gauge. -/
theorem exact_factor_links (ν : Measure SU2) [ν.IsHaarMeasure] [IsProbabilityMeasure ν] :
    ∃ μ : Measure (Wt n t), μ.IsAddHaarMeasure ∧ MeasurePreserving (Lam (n := n) (t := t)) ((volume : Measure (V0 n t)).prod μ) volume ∧
      ∀ D : Set (Wt n t), Dom D → ∀ F : (Lk n t → SU2) → ℝ≥0∞, Measurable F → (∀ U, F U ≤ 1) → (∀ h U, F (gU h U) = F U) →
        (∀ U, F (fl U) = F U) →
        ENNReal.ofReal (jg 1 ^ Fintype.card (Tx n t)) * ∫⁻ U in Ns D, F U ∂hp ν (Lk n t)
          = ∫⁻ a in D, ENNReal.ofReal (Jc a * ∏ e, dr (cq a.1 e)) * F (rb (QQ 1 a.1)) ∂μ := by
  obtain ⟨μ, i, hμ⟩ := exists_mu (n := n) (t := t)
  refine ⟨μ, i, hμ, fun D hD F mF bF iF fF => ?_⟩
  haveI := haar_right ν
  have mp : MeasurePreserving (rc (n := n) (t := t)) (hp ν (Lk n t)) (hp ν (Lk n t)) := mp_pi ν (fun _ => 1) fun e : Lk n t => (As sp e.1 e.2)⁻¹
  have mrb : Measurable (rb (n := n) (t := t)) := measurable_pi_lambda _ fun e => (measurable_pi_apply e).mul_const _
  have mfl : Measurable (fl (n := n) (t := t)) := (mp_pi ν zc fun _ => 1).measurable
  have mS := (one_sector hD ν hμ).1
  have E := exact_factor hD ν hμ (fun u => F (rb u)) (mF.comp mrb) (fun u => bF _) (fun h u => by rw [← gU_rb, iF]) fun u => by rw [← fl_rb, fF]
  rw [Ns_eq]
  have e : ∫⁻ U in rc ⁻¹' (Su D ∪ fl ⁻¹' Su D), F U ∂hp ν (Lk n t) = ∫⁻ u in Su D ∪ fl ⁻¹' Su D, F (rb u) ∂hp ν (Lk n t) := by
    refine Eq.trans ?_ (mp.setLIntegral_comp_preimage (mS.union (mfl mS)) (mF.comp mrb))
    exact lintegral_congr fun U => by simp only [Function.comp, rb_rc]
  rw [e]; exact E

/-! ### Normalisation -/

theorem qs_deriv0 : HasFDerivAt qs (ContinuousLinearMap.id ℝ ℍ[ℝ]) 0 := by
  have e : qs = fun p : ℍ[ℝ] => √(1 - ‖p‖ ^ 2) • (1 : ℍ[ℝ]) + p := by
    funext p; unfold qs sg; congr 1; ext <;> simp
  have a : HasFDerivAt (fun p : ℍ[ℝ] => ‖p‖ ^ 2) (0 : ℍ[ℝ] →L[ℝ] ℝ) 0 := by
    have := (hasStrictFDerivAt_norm_sq (0 : ℍ[ℝ])).hasFDerivAt
    simpa using this
  have b : HasFDerivAt (fun p : ℍ[ℝ] => √(1 - ‖p‖ ^ 2)) (0 : ℍ[ℝ] →L[ℝ] ℝ) 0 := by
    have := (a.const_sub 1).sqrt (by simp)
    simpa using this
  have c := (b.smul_const (1 : ℍ[ℝ])).add (hasFDerivAt_id (0 : ℍ[ℝ]))
  rw [e]
  refine c.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp

/-- The Jacobian factor is one at the reference. -/
theorem Jc_zero : Jc (0 : Wt n t) = 1 := by
  have z : Lam ((0 : V0 n t), (0 : Wt n t)) = 0 := map_zero _
  have q0 : qs (0 : ℍ[ℝ]) = 1 := by unfold qs sg; simp
  have H : HasFDerivAt (Pt (n := n) (t := t)) (ContinuousLinearMap.id ℝ (V1 n t)) 0 := by
    rw [hasFDerivAt_pi']
    intro q
    let S : V1 n t →L[ℝ] V0 n t × Wt n t := (Lam (n := n) (t := t)).symm.toContinuousLinearMap
    let A : V1 n t →L[ℝ] ℍ[ℝ] := (cqL q.1.2).comp ((ContinuousLinearMap.fst ℝ _ _).comp S)
    let B : V1 n t →L[ℝ] ℍ[ℝ] := (cqL q.1).comp ((Wt n t).subtypeL.comp ((ContinuousLinearMap.snd ℝ _ _).comp S))
    let C : V1 n t →L[ℝ] ℍ[ℝ] := (TfL q.1).comp ((ContinuousLinearMap.fst ℝ _ _).comp S)
    have dd : ∀ T : V1 n t →L[ℝ] ℍ[ℝ], HasFDerivAt (fun ζ => qs (T ζ)) T 0 := fun T => by
      have h : HasFDerivAt qs (ContinuousLinearMap.id ℝ ℍ[ℝ]) (T 0) := by rw [map_zero]; exact qs_deriv0
      exact h.comp (0 : V1 n t) T.hasFDerivAt
    have m := (coL q.2).hasFDerivAt.comp (0 : V1 n t) (((dd A).mul' (dd B)).mul' (dd C))
    have e : (fun ζ : V1 n t => Pt ζ q) = (coL q.2) ∘ fun ζ => qs (A ζ) * qs (B ζ) * qs (C ζ) := rfl
    change HasFDerivAt (fun ζ : V1 n t => Pt ζ q) _ 0
    rw [e]
    refine m.congr_fderiv (ContinuousLinearMap.ext fun ζ => ?_)
    have k : Lam (Lam.symm ζ) = ζ := Lam.apply_symm_apply ζ
    have k' : ζ q = co q.2 (cq (Lam.symm ζ).2.1 q.1 - cq (grL (Lam.symm ζ).1) q.1) := by
      conv_lhs => rw [← k, Lam_ap]
      unfold cq; rw [← iq_sub, co_iq]; rfl
    have r : co q.2 (cq (Lam.symm ζ).2.1 q.1 - cq (grL (Lam.symm ζ).1) q.1) = co q.2 (A ζ + B ζ + C ζ) := by
      rw [cq_grL]
      change co q.2 (B ζ - (Ts sp q.1.1 (f0 (Lam.symm ζ).1) q.1.2 - A ζ)) = co q.2 (A ζ + B ζ + -(Ts sp q.1.1 (f0 (Lam.symm ζ).1) q.1.2))
      congr 1; abel
    change _ = ζ q
    rw [k', r]
    have m0 : ((fun ζ => qs (A ζ)) * fun ζ => qs (B ζ)) 0 = 1 := by
      change qs (A 0) * qs (B 0) = 1
      rw [map_zero, map_zero, q0, one_mul]
    simp only [m0, map_zero, q0, ContinuousLinearMap.comp_apply, _root_.add_apply, _root_.smul_apply, one_smul, MulOpposite.op_one]
    change co q.2 _ = co q.2 _
    congr 1; abel
  unfold Jc
  rw [z, H.fderiv, ContinuousLinearMap.det]
  simp

end P4.Tor
