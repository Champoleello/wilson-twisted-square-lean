import P4Uniform.VJoin
import P4Uniform.YGauge

/-!
# The exact formula at small action, with threshold `t² S`
-/

open Quaternion Finset MeasureTheory ENNReal

namespace P4.Tor
variable {n t : ℕ} [NeZero n] [NeZero t]

/-- **Small action configurations are gauge equivalent to admissible fields**, threshold `t² S`. -/
theorem small_mem5 (U : Fin 3 → Tx n t → SU2) {σ : ℝ} (hnt : n ≤ t) (hS : (t : ℝ) ^ 2 * St U ≤ 1 / 400000000000)
    (hσ : 8 * St U ≤ σ) : (fun e : Lk n t => U e.1 e.2) ∈ Ns (Da n t σ) := by
  obtain ⟨s, h, d, v, K⟩ := torus_gauge5 U hnt hS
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

/-- **Exact formula at small action**, threshold `t² ε`. The integral of a gauge invariant, flip invariant function supported on small action
is an integral over small transverse fields. -/
theorem small_action_integral5 (ν : Measure SU2) [ν.IsHaarMeasure] [IsProbabilityMeasure ν] :
    ∃ μ : Measure (Wt n t), μ.IsAddHaarMeasure ∧ MeasurePreserving (Lam (n := n) (t := t)) ((volume : Measure (V0 n t)).prod μ) volume ∧
      ∀ ε σ : ℝ, n ≤ t → (t : ℝ) ^ 2 * ε ≤ 1 / 400000000000 → 8 * ε ≤ σ → (t : ℝ) ^ 2 * σ ≤ 1 / 240 →
      ∀ F : (Lk n t → SU2) → ℝ≥0∞, Measurable F → (∀ U, F U ≤ 1) → (∀ h U, F (gU h U) = F U) → (∀ U, F (fl U) = F U) →
        (∀ U, ε < St (fun i x => U (i, x)) → F U = 0) →
        ENNReal.ofReal (jg 1 ^ Fintype.card (Tx n t)) * ∫⁻ U, F U ∂hp ν (Lk n t)
          = ∫⁻ a in Da n t σ, ENNReal.ofReal (Jc a * ∏ e, dr (cq a.1 e)) * F (rb (QQ 1 a.1)) ∂μ := by
  obtain ⟨μ, i, hμ, E⟩ := exact_factor_links (n := n) (t := t) ν
  refine ⟨μ, i, hμ, fun ε σ hnt h1 h2 h3 F mF bF iF fF z => ?_⟩
  rw [← E _ (dom_Da (by exact_mod_cast hnt) le_rfl h3) F mF bF iF fF]
  congr 1
  refine (setLIntegral_eq_of_support_subset fun U hU => ?_).symm
  have s : St (fun i x => U (i, x)) ≤ ε := by
    by_contra q; exact hU (z U (not_le.1 q))
  exact small_mem5 (fun i x => U (i, x)) hnt ((mul_le_mul_of_nonneg_left s (by positivity)).trans h1) (by linarith)

end P4.Tor
