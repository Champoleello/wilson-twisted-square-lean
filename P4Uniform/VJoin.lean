import P4Uniform.VAdm
import P4Uniform.UEnd
import P4Uniform.TMain

/-!
# Small action integrals are exactly integrals over transverse fields

The gauge of `P4.torus_gauge` lands in the admissible fields of the exact gauge fixing formula.
-/

open Quaternion Finset MeasureTheory ENNReal

namespace P4.Tor
variable {n t : ℕ} [NeZero n] [NeZero t]

/-- Components of a transverse coordinate field. -/
noncomputable abbrev fa (a : Wt n t) (i : Fin 3) : Fld n t := f1 i a.1

/-- Small transverse fields with energy at most `σ`. -/
def Da (n t : ℕ) [NeZero n] [NeZero t] (σ : ℝ) : Set (Wt n t) := {a | (∀ e, ‖cq a.1 e‖ ≤ 1 / 4) ∧ Kn (fa a) ≤ σ}

theorem continuous_Kn : Continuous fun a : Wt n t => Kn (fa a) := by
  unfold Kn
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  have c : Continuous fun a : Wt n t => f1 j a.1 := ((f1 (n := n) (t := t) j).comp (Wt n t).subtype).continuous_of_finiteDimensional
  exact ((((Ts sp i).continuous.comp c).sub c).norm).pow 2

theorem compact_Da (σ : ℝ) : IsCompact (Da n t σ) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ((Metric.isBounded_closedBall (x := (0 : Wt n t)) (r := 1 / 4)).subset ?_)
  · have : Da n t σ = (⋂ e, {a : Wt n t | ‖cq a.1 e‖ ≤ 1 / 4}) ∩ {a | Kn (fa a) ≤ σ} := by ext; simp [Da]
    rw [this]
    exact (isClosed_iInter fun e => isClosed_le ((continuous_cq e).comp continuous_subtype_val).norm continuous_const).inter
      (isClosed_le continuous_Kn continuous_const)
  · intro a ha
    rw [mem_closedBall_zero_iff]
    change ‖a.1‖ ≤ 1 / 4
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    rintro ⟨e, c⟩
    exact (abs_le_nrm_cq a.1 e c).trans (ha.1 e)

/-- Small energy is admissible. -/
theorem dom_Da {L σ : ℝ} (hn : (n : ℝ) ≤ L) (ht : (t : ℝ) ≤ L) (h : L ^ 2 * σ ≤ 1 / 240) : Dom (Da n t σ) where
  cpt := compact_Da σ
  tr a ha := ⟨fun i x => cq_re a.1 (i, x), fun i x => ha.1 (i, x), dv_zero a⟩
  okp a ha := okr_of (fun i x => cq_re a.1 (i, x)) hn ht ((mul_le_mul_of_nonneg_left ha.2 (sq_nonneg L)).trans h) (Or.inl rfl)
  okm a ha := okr_of (fun i x => cq_re a.1 (i, x)) hn ht ((mul_le_mul_of_nonneg_left ha.2 (sq_nonneg L)).trans h) (Or.inr rfl)

omit [NeZero n] [NeZero t] in
theorem Ar_flip {s : ℝ} (hs : s = 1 ∨ s = -1) (i : Fin 3) (x : Tx n t) : Ar s i x = (zz s i x : ℍ[ℝ]) * Ar 1 i x := by
  fin_cases i
  · simp [Ar, zz]
  · simp [Ar, zz]
  · simp only [Ar, zz, Fin.reduceFinMk, Matrix.cons_val, true_and]; split_ifs <;> simp

theorem Ts_flip (s : TSg) (i : Fin 3) : (Ts s i : Fld n t ≃ₗᵢ[ℝ] Fld n t) = Ts sp i := by
  ext1 f; ext1 x
  rw [Ts_ap, Ts_ap, Ar_flip s.2]
  rcases zz_sq s.2 i x with q | q <;> rw [q] <;> simp [sp]

/-- Coordinates of the imaginary parts of a configuration. -/
noncomputable def yv (s : TSg) (W : Fin 3 → Tx n t → SU2) : V1 n t := fun p => co p.2 (vl s W p.1.1 p.1.2)

theorem cq_yv (s : TSg) (W : Fin 3 → Tx n t → SU2) (e : Lk n t) : cq (yv s W) e = vl s W e.1 e.2 :=
  iq_co (q := vl s W e.1 e.2) (by change ((ul s W e.1 e.2).im).re = 0; simp)

theorem f1_yv (s : TSg) (W : Fin 3 → Tx n t → SU2) (i : Fin 3) : f1 i (yv s W) = vl s W i := by ext1 x; exact cq_yv s W (i, x)

/-- A transverse configuration close to a flat reference is a chart point. -/
theorem link_form (s : TSg) (W : Fin 3 → Tx n t → SU2) (hW : ∀ i x, ‖ul s W i x - 1‖ ^ 2 ≤ 1) :
    (fun e : Lk n t => W e.1 e.2) = rb (QQ 1 (yv s W)) ∨ (fun e : Lk n t => W e.1 e.2) = fl (rb (QQ 1 (yv s W))) := by
  have k : ∀ e : Lk n t, (W e.1 e.2 : ℍ[ℝ]) = (zz s.1 e.1 e.2 : ℍ[ℝ]) * (rb (QQ 1 (yv s W)) e : ℍ[ℝ]) := fun e => by
    have a : (W e.1 e.2 : ℍ[ℝ]) = ul s W e.1 e.2 * Ar s.1 e.1 e.2 := by
      change _ = (W e.1 e.2 : ℍ[ℝ]) * star (Ar s.1 e.1 e.2) * Ar s.1 e.1 e.2
      rw [mul_assoc, ustar_mul (Ar_norm s.2 _ _), mul_one]
    have b : (QQ 1 (yv s W) e : ℍ[ℝ]) = ul s W e.1 e.2 := by
      have r := (near_im (ul_norm s W e.1 e.2) (hW _ _)).1
      have v : vl s W e.1 e.2 = (ul s W e.1 e.2).im := rfl
      rw [QQ_coe _ _ (by rw [cq_yv, v]; exact (im_norm_le _).trans (ul_norm s W e.1 e.2).le), cq_yv, v]
      exact qs_of_unit (ul_norm s W e.1 e.2) (by linarith)
    unfold rb
    rw [Metric.unitSphere.coe_mul, b, a, Ar_flip s.2, ← mul_assoc, ← mul_assoc, Quaternion.coe_commutes]; rfl
  rcases s.2 with h | h
  · left; funext e; apply Subtype.ext
    rw [k e, h, zz_one, Quaternion.coe_one, one_mul]
  · right; funext e; apply Subtype.ext
    rw [fl_coe, k e, h]

/-- **Small action configurations are gauge equivalent to admissible fields.** -/
theorem small_mem (U : Fin 3 → Tx n t → SU2) {L σ : ℝ} (hn : (n : ℝ) ≤ L) (ht : (t : ℝ) ≤ L) (hS : L ^ 4 * St U ≤ 1 / 2028000)
    (hσ : 8 * St U ≤ σ) : (fun e : Lk n t => U e.1 e.2) ∈ Ns (Da n t σ) := by
  obtain ⟨s, h, d, v, K⟩ := torus_gauge U hn ht hS
  obtain ⟨W, hW⟩ : ∃ W, W = ga h U := ⟨_, rfl⟩
  rw [← hW] at d v K
  have pt : ∀ i x, ‖ul s W i x - 1‖ ^ 2 ≤ 1 / 400 := fun i x => by
    have a := single_le_sum (f := fun x => ‖ul s W i x - 1‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ x)
    have b := single_le_sum (f := fun i => ∑ x, ‖ul s W i x - 1‖ ^ 2) (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i)
    unfold Ds at d
    dsimp only at a b; linarith
  have w : yv s W ∈ Wt n t := by
    rw [LinearMap.mem_ker]; funext p
    change co p.2 ((∑ i, ((Ts sp i).symm (f1 i (yv s W)) - f1 i (yv s W))) p.1) = 0
    simp only [f1_yv, ← Ts_flip s]
    rw [v]
    change co p.2 (0 : ℍ[ℝ]) = 0
    have := co_smul' p.2 0 (0 : ℍ[ℝ])
    rwa [zero_smul, zero_mul] at this
  refine ⟨h, ⟨yv s W, w⟩, ⟨fun e => ?_, ?_⟩, ?_⟩
  · change ‖cq (yv s W) e‖ ≤ 1 / 4
    rw [cq_yv]
    have a : vl s W e.1 e.2 = (ul s W e.1 e.2 - 1).im := by change (ul s W e.1 e.2).im = _; ext <;> simp
    rw [a]
    have := im_norm_le (ul s W e.1 e.2 - 1)
    nlinarith [pt e.1 e.2, norm_nonneg (ul s W e.1 e.2 - 1)]
  · change Kn (fun i => f1 i (yv s W)) ≤ σ
    unfold Kn
    simp only [f1_yv, ← Ts_flip s]
    exact K.trans hσ
  · have g : gU h (fun e : Lk n t => U e.1 e.2) = fun e => W e.1 e.2 := by rw [hW]; rfl
    rw [g]
    exact link_form s W fun i x => (pt i x).trans (by norm_num)

/-- **Exact formula at small action.** The integral of a gauge invariant, flip invariant function supported on small action
is an integral over small transverse fields. -/
theorem small_action_integral (ν : Measure SU2) [ν.IsHaarMeasure] [IsProbabilityMeasure ν] :
    ∃ μ : Measure (Wt n t), μ.IsAddHaarMeasure ∧ MeasurePreserving (Lam (n := n) (t := t)) ((volume : Measure (V0 n t)).prod μ) volume ∧
      ∀ L ε σ : ℝ, (n : ℝ) ≤ L → (t : ℝ) ≤ L → L ^ 4 * ε ≤ 1 / 2028000 → 8 * ε ≤ σ → L ^ 2 * σ ≤ 1 / 240 →
      ∀ F : (Lk n t → SU2) → ℝ≥0∞, Measurable F → (∀ U, F U ≤ 1) → (∀ h U, F (gU h U) = F U) → (∀ U, F (fl U) = F U) →
        (∀ U, ε < St (fun i x => U (i, x)) → F U = 0) →
        ENNReal.ofReal (jg 1 ^ Fintype.card (Tx n t)) * ∫⁻ U, F U ∂hp ν (Lk n t)
          = ∫⁻ a in Da n t σ, ENNReal.ofReal (Jc a * ∏ e, dr (cq a.1 e)) * F (rb (QQ 1 a.1)) ∂μ := by
  obtain ⟨μ, i, hμ, E⟩ := exact_factor_links (n := n) (t := t) ν
  refine ⟨μ, i, hμ, fun L ε σ hn ht h1 h2 h3 F mF bF iF fF z => ?_⟩
  rw [← E _ (dom_Da hn ht h3) F mF bF iF fF]
  congr 1
  refine (setLIntegral_eq_of_support_subset fun U hU => ?_).symm
  have s : St (fun i x => U (i, x)) ≤ ε := by
    by_contra q; exact hU (z U (not_le.1 q))
  exact small_mem (fun i x => U (i, x)) hn ht ((mul_le_mul_of_nonneg_left s (by positivity)).trans h1) (by linarith)

end P4.Tor
