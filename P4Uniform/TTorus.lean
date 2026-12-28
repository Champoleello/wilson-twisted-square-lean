import P4Uniform.TWeitz
import P4Uniform.TQuat
import P4Uniform.TLady
import Mathlib.Analysis.Normed.Field.UnitBall

/-!
# The twisted torus

Sites `(ℤ/n)² × ℤ/t`, a flat reference configuration with holonomies `i, j, ±1`, and the covariant shifts.
-/

open Quaternion Finset

namespace P4

abbrev Tx (n t : ℕ) := ZMod n × ZMod n × ZMod t

variable {n t : ℕ}

/-- The three steps. -/
def es : Fin 3 → Tx n t := ![(1, 0, 0), (0, 1, 0), (0, 0, 1)]

/-- Reference links. The third holonomy is the sign `s`. -/
noncomputable def Ar (s : ℝ) : Fin 3 → Tx n t → ℍ[ℝ] :=
  ![fun x => if x.1.val + 1 = n then qi else 1, fun x => if x.2.1.val + 1 = n then qj else 1,
    fun x => if x.2.2.val + 1 = t then (s : ℍ[ℝ]) else 1]

/-- The twist: one plaquette of type `(12)` in every section. -/
def tw (x : Tx n t) : ℝ := if x.1.val + 1 = n ∧ x.2.1.val + 1 = n then -1 else 1

/-- Twist of a pair of directions. -/
def eta (i j : Fin 3) (x : Tx n t) : ℝ := if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then tw x else 1

theorem eta_sq (i j : Fin 3) (x : Tx n t) : eta i j x = 1 ∨ eta i j x = -1 := by
  unfold eta tw; split_ifs <;> simp

theorem Ar_norm {s : ℝ} (hs : s = 1 ∨ s = -1) (i : Fin 3) (x : Tx n t) : ‖Ar s i x‖ = 1 := by
  fin_cases i <;> simp only [Ar, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;> split_ifs
  · exact nqi
  · exact norm_one
  · exact nqj
  · exact norm_one
  · rw [Quaternion.norm_coe]; rcases hs with h | h <;> rw [h] <;> simp
  · exact norm_one

/-- The reference is flat, up to the twist. -/
theorem Ar_flat (s : ℝ) (i j : Fin 3) (x : Tx n t) :
    Ar s i x * Ar s j (x + es i) = (eta i j x : ℍ[ℝ]) * (Ar s j x * Ar s i (x + es j)) := by
  fin_cases i <;> fin_cases j <;>
    simp only [Ar, es, eta, tw, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Prod.fst_add, Prod.snd_add, add_zero,
      Fin.isValue, Fin.reduceEq, and_false, false_and, or_false, false_or, and_true, true_and, if_true, if_false,
      Quaternion.coe_one, one_mul, zero_ne_one, one_ne_zero, or_self, and_self] <;>
    split_ifs <;> simp_all [qij, qji, Quaternion.coe_commutes]

theorem umul_star {a : ℍ[ℝ]} (h : ‖a‖ = 1) : a * star a = 1 := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, h]; simp

theorem ustar_mul {a : ℍ[ℝ]} (h : ‖a‖ = 1) : star a * a = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, h]; simp

theorem conj_norm {a : ℍ[ℝ]} (h : ‖a‖ = 1) (q : ℍ[ℝ]) : ‖a * q * star a‖ = ‖q‖ := by
  rw [norm_mul, norm_mul, norm_star, h, one_mul, mul_one]

variable [NeZero n] [NeZero t]

/-- Quaternion fields on sites, with the `ℓ²` norm. -/
abbrev Fld (n t : ℕ) [NeZero n] [NeZero t] := PiLp 2 fun _ : Tx n t => ℍ[ℝ]

/-- The reference with its sign and the proof that it is a sign. -/
abbrev TSg := {s : ℝ // s = 1 ∨ s = -1}

/-- Covariant shift. -/
noncomputable def Ts (s : TSg) (i : Fin 3) : Fld n t ≃ₗᵢ[ℝ] Fld n t where
  toFun f := WithLp.toLp 2 fun x => Ar s.1 i x * f (x + es i) * star (Ar s.1 i x)
  invFun f := WithLp.toLp 2 fun x => star (Ar s.1 i (x - es i)) * f (x - es i) * Ar s.1 i (x - es i)
  map_add' f g := by ext1 x; simp [mul_add, add_mul]
  map_smul' c f := by ext1 x; simp
  left_inv f := by
    ext1 x
    have h := ustar_mul (Ar_norm s.2 i (x - es i))
    simp only [sub_add_cancel]
    calc _ = (star (Ar s.1 i (x - es i)) * Ar s.1 i (x - es i)) * f x * (star (Ar s.1 i (x - es i)) * Ar s.1 i (x - es i)) := by
          noncomm_ring
      _ = _ := by rw [h, one_mul, mul_one]
  right_inv f := by
    ext1 x
    have h := umul_star (Ar_norm s.2 i x)
    simp only [add_sub_cancel_right]
    calc _ = (Ar s.1 i x * star (Ar s.1 i x)) * f x * (Ar s.1 i x * star (Ar s.1 i x)) := by noncomm_ring
      _ = _ := by rw [h, one_mul, mul_one]
  norm_map' f := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    change ∑ x, ‖Ar s.1 i x * f (x + es i) * star (Ar s.1 i x)‖ ^ 2 = _
    simp only [conj_norm (Ar_norm s.2 i _)]
    exact Equiv.sum_comp (Equiv.addRight (es i)) fun x => ‖f x‖ ^ 2

theorem Ts_ap (s : TSg) (i : Fin 3) (f : Fld n t) (x : Tx n t) :
    Ts s i f x = Ar s.1 i x * f (x + es i) * star (Ar s.1 i x) := rfl

theorem Ts_comm (s : TSg) (i j : Fin 3) (f : Fld n t) : Ts s i (Ts s j f) = Ts s j (Ts s i f) := by
  ext1 x
  rw [Ts_ap, Ts_ap, Ts_ap, Ts_ap]
  have h := Ar_flat s.1 i j x
  have e : x + es i + es j = x + es j + es i := add_right_comm _ _ _
  rw [e]
  calc _ = (Ar s.1 i x * Ar s.1 j (x + es i)) * f (x + es j + es i) * star (Ar s.1 i x * Ar s.1 j (x + es i)) := by
        rw [star_mul]; noncomm_ring
    _ = (Ar s.1 j x * Ar s.1 i (x + es j)) * f (x + es j + es i) * star (Ar s.1 j x * Ar s.1 i (x + es j)) := by
        rw [h]; rcases eta_sq i j x with q | q <;> rw [q] <;> simp
    _ = _ := by rw [star_mul]; noncomm_ring

theorem nrm2 (f : Fld n t) : ‖f‖ ^ 2 = ∑ x, ‖f x‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ _

end P4
