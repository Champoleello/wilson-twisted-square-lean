import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Weitzenböck identity for commuting isometries

For commuting linear isometries `T i` with differences `D i = T i - 1`, curl and divergence of a triple control
all differences, with equality. No boundary term appears.
-/

open scoped InnerProductSpace

namespace P4
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem adj_cross (S T : E ≃ₗᵢ[ℝ] E) (hc : ∀ f, S (T f) = T (S f)) (a b : E) :
    ⟪S.symm a - a, T.symm b - b⟫_ℝ = ⟪T a - a, S b - b⟫_ℝ := by
  have h1 : ⟪S.symm a, b⟫_ℝ = ⟪a, S b⟫_ℝ := by
    rw [← S.inner_map_map, S.apply_symm_apply]
  have h2 : ⟪a, T.symm b⟫_ℝ = ⟪T a, b⟫_ℝ := by
    rw [← T.inner_map_map, T.apply_symm_apply]
  have h3 : ⟪S.symm a, T.symm b⟫_ℝ = ⟪T a, S b⟫_ℝ := by
    rw [← S.inner_map_map, ← T.inner_map_map, S.apply_symm_apply, ← hc, T.apply_symm_apply]
  simp only [inner_sub_left, inner_sub_right, h1, h2, h3]
  ring

theorem adj_norm (S : E ≃ₗᵢ[ℝ] E) (a : E) : ‖S.symm a - a‖ = ‖S a - a‖ := by
  rw [← S.norm_map, map_sub, S.apply_symm_apply, norm_sub_rev]

theorem weitz3 (T : Fin 3 → E ≃ₗᵢ[ℝ] E) (hc : ∀ i j f, T i (T j f) = T j (T i f)) (v : Fin 3 → E) :
    ‖(T 0 (v 1) - v 1) - (T 1 (v 0) - v 0)‖ ^ 2 + ‖(T 0 (v 2) - v 2) - (T 2 (v 0) - v 0)‖ ^ 2
      + ‖(T 1 (v 2) - v 2) - (T 2 (v 1) - v 1)‖ ^ 2 + ‖∑ i, ((T i).symm (v i) - v i)‖ ^ 2
      = ∑ i, ∑ j, ‖T i (v j) - v j‖ ^ 2 := by
  have c01 := adj_cross (T 0) (T 1) (hc 0 1) (v 0) (v 1)
  have c02 := adj_cross (T 0) (T 2) (hc 0 2) (v 0) (v 2)
  have c12 := adj_cross (T 1) (T 2) (hc 1 2) (v 1) (v 2)
  have n0 := adj_norm (T 0) (v 0)
  have n1 := adj_norm (T 1) (v 1)
  have n2 := adj_norm (T 2) (v 2)
  simp only [Fin.sum_univ_three]
  rw [@norm_sub_sq_real _ _ _ (T 0 (v 1) - v 1), @norm_sub_sq_real _ _ _ (T 0 (v 2) - v 2),
    @norm_sub_sq_real _ _ _ (T 1 (v 2) - v 2), norm_add_sq_real, norm_add_sq_real, inner_add_left, n0, n1, n2, c01, c02, c12,
    real_inner_comm (T 0 (v 1) - v 1), real_inner_comm (T 0 (v 2) - v 2), real_inner_comm (T 1 (v 2) - v 2)]
  ring

end P4
