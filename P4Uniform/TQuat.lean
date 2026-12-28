import Mathlib.Analysis.Quaternion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FinCases

/-!
# Nearly anticommuting unit quaternions

If two unit quaternions anticommute up to `δ`, a rotation moves them to `i, j` up to `4 δ`. A third one that
nearly commutes with both is then close to `1` or `-1`.
-/

open Quaternion

namespace P4

/-- The three units. -/
def qi : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
def qj : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
def qk : ℍ[ℝ] := ⟨0, 0, 0, 1⟩

theorem qii : qi * qi = -1 := by ext <;> simp [qi]
theorem qjj : qj * qj = -1 := by ext <;> simp [qj]
theorem qkk : qk * qk = -1 := by ext <;> simp [qk]
theorem qij : qi * qj = qk := by ext <;> simp [qi, qj, qk]
theorem qji : qj * qi = -qk := by ext <;> simp [qi, qj, qk]
theorem qik : qi * qk = -qj := by ext <;> simp [qi, qj, qk]
theorem qki : qk * qi = qj := by ext <;> simp [qi, qj, qk]
theorem qjk : qj * qk = qi := by ext <;> simp [qi, qj, qk]
theorem qkj : qk * qj = -qi := by ext <;> simp [qi, qj, qk]

theorem nsq (q : ℍ[ℝ]) : ‖q‖ ^ 2 = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']

theorem tnorm_one_of {q : ℍ[ℝ]} (h : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1) : ‖q‖ = 1 := by
  have := nsq q
  rw [h] at this
  nlinarith [norm_nonneg q]

theorem nqi : ‖qi‖ = 1 := tnorm_one_of (by simp [qi])
theorem nqj : ‖qj‖ = 1 := tnorm_one_of (by simp [qj])
theorem nqk : ‖qk‖ = 1 := tnorm_one_of (by simp [qk])

/-- The square of a unit quaternion that nearly anticommutes with another one. -/
theorem sq_near {p q : ℍ[ℝ]} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) : ‖p * p + 1‖ ≤ ‖p * q + q * p‖ := by
  have sp : p * star p = 1 := by rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hp]; simp
  have sq' : star q * q = 1 := by rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hq]; simp
  have a : p * p + 1 = p * (p + star p) := by rw [mul_add, sp]
  have b : p + star p = ((2 * p.re : ℝ) : ℍ[ℝ]) := by rw [Quaternion.self_add_star]; push_cast; rfl
  have c : (star q * (p * q + q * p)).re = 2 * p.re := by
    have e : star q * (p * q + q * p) = star q * p * q + p := by
      rw [mul_add, ← mul_assoc, ← mul_assoc, sq', one_mul]
    have n := nsq q
    rw [hq] at n
    rw [e]
    simp
    linear_combination (-p.re) * n
  rw [a, norm_mul, hp, one_mul, b, Quaternion.norm_coe, ← c]
  calc _ ≤ ‖star q * (p * q + q * p)‖ := by
        have := nsq (star q * (p * q + q * p))
        have h1 := sq_nonneg (star q * (p * q + q * p)).imI
        have h2 := sq_nonneg (star q * (p * q + q * p)).imJ
        have h3 := sq_nonneg (star q * (p * q + q * p)).imK
        exact abs_le_of_sq_le_sq (by linarith) (norm_nonneg _)
    _ = _ := by rw [norm_mul, norm_star, hq, one_mul]

/-- Averaging over the quaternion group. -/
noncomputable def Gz (p q z : ℍ[ℝ]) : ℍ[ℝ] := z - qi * z * p - qj * z * q - qk * z * (p * q)

theorem Gz_i (p q z : ℍ[ℝ]) : qi * Gz p q z - Gz p q z * p
    = qi * z * (p * p + 1) + qj * z * (p * q + q * p) + qk * z * (p * (p * q + q * p) - (p * p + 1) * q) := by
  have e1 : qi * Gz p q z = qi * z - qi * qi * z * p - qi * qj * z * q - qi * qk * z * (p * q) := by unfold Gz; noncomm_ring
  rw [e1, qii, qij, qik]; unfold Gz; noncomm_ring

theorem Gz_j (p q z : ℍ[ℝ]) : qj * Gz p q z - Gz p q z * q = qj * z * (q * q + 1) + qk * z * p * (q * q + 1) := by
  have e1 : qj * Gz p q z = qj * z - qj * qi * z * p - qj * qj * z * q - qj * qk * z * (p * q) := by unfold Gz; noncomm_ring
  rw [e1, qji, qjj, qjk]; unfold Gz; noncomm_ring

theorem Gz_sum (p q : ℍ[ℝ]) : Gz p q 1 - qi * Gz p q qi - qj * Gz p q qj - qk * Gz p q qk = 4 := by
  have a : qi * Gz p q qi = qi * qi - qi * qi * qi * p - qi * qj * qi * q - qi * qk * qi * (p * q) := by unfold Gz; noncomm_ring
  have b : qj * Gz p q qj = qj * qj - qj * qi * qj * p - qj * qj * qj * q - qj * qk * qj * (p * q) := by unfold Gz; noncomm_ring
  have c : qk * Gz p q qk = qk * qk - qk * qi * qk * p - qk * qj * qk * q - qk * qk * qk * (p * q) := by unfold Gz; noncomm_ring
  rw [a, b, c]
  simp only [qii, qjj, qkk, qij, qik, qji, qjk, qki, qkj, neg_mul, one_mul]
  unfold Gz
  rw [show (4 : ℍ[ℝ]) = 1 + 1 + 1 + 1 by norm_num]
  noncomm_ring

theorem exists_z (p q : ℍ[ℝ]) : ∃ z : ℍ[ℝ], ‖z‖ = 1 ∧ 1 ≤ ‖Gz p q z‖ := by
  by_contra! h
  have h0 := h 1 norm_one
  have h1 := h qi nqi
  have h2 := h qj nqj
  have h3 := h qk nqk
  have s := congrArg norm (Gz_sum p q)
  have n4 : ‖(4 : ℍ[ℝ])‖ = 4 := by
    have : (4 : ℍ[ℝ]) = ((4 : ℝ) : ℍ[ℝ]) := by norm_cast
    rw [this, Quaternion.norm_coe]; norm_num
  rw [n4] at s
  have t : ‖Gz p q 1 - qi * Gz p q qi - qj * Gz p q qj - qk * Gz p q qk‖
      ≤ ‖Gz p q 1‖ + ‖qi * Gz p q qi‖ + ‖qj * Gz p q qj‖ + ‖qk * Gz p q qk‖ :=
    (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
  simp only [norm_mul, nqi, nqj, nqk, one_mul] at t
  linarith

/-- Rotation of a nearly anticommuting pair. -/
theorem rot_pair {p q : ℍ[ℝ]} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    ∃ g : ℍ[ℝ], ‖g‖ = 1 ∧ ‖qi * g - g * p‖ ≤ 4 * ‖p * q + q * p‖ ∧ ‖qj * g - g * q‖ ≤ 4 * ‖p * q + q * p‖ := by
  obtain ⟨z, hz, hG⟩ := exists_z p q
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ‖p * q + q * p‖ := ⟨_, rfl⟩
  have d0 : 0 ≤ δ := hδ ▸ norm_nonneg _
  have s1 : ‖p * p + 1‖ ≤ δ := hδ ▸ sq_near hp hq
  have s2 : ‖q * q + 1‖ ≤ δ := by rw [hδ, add_comm (p * q)]; exact sq_near hq hp
  have G0 : 0 < ‖Gz p q z‖ := by linarith
  have key : ∀ (a b : ℍ[ℝ]), ‖a * Gz p q z - Gz p q z * b‖ ≤ 4 * δ →
      ‖a * (((‖Gz p q z‖⁻¹ : ℝ) : ℍ[ℝ]) * Gz p q z) - ((‖Gz p q z‖⁻¹ : ℝ) : ℍ[ℝ]) * Gz p q z * b‖ ≤ 4 * δ := fun a b h => by
    have : a * (((‖Gz p q z‖⁻¹ : ℝ) : ℍ[ℝ]) * Gz p q z) - ((‖Gz p q z‖⁻¹ : ℝ) : ℍ[ℝ]) * Gz p q z * b
        = ((‖Gz p q z‖⁻¹ : ℝ) : ℍ[ℝ]) * (a * Gz p q z - Gz p q z * b) := by
      rw [← mul_assoc, ← Quaternion.coe_commutes]; noncomm_ring
    rw [this, norm_mul, Quaternion.norm_coe, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ 1 * (4 * δ) := mul_le_mul (inv_le_one_of_one_le₀ hG) h (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  refine ⟨((‖Gz p q z‖⁻¹ : ℝ) : ℍ[ℝ]) * Gz p q z, ?_, ?_, ?_⟩
  · rw [norm_mul, Quaternion.norm_coe, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ G0.ne']
  · rw [← hδ]
    refine key _ _ ?_
    rw [Gz_i]
    have t1 : ‖qi * z * (p * p + 1)‖ ≤ δ := by rw [norm_mul, norm_mul, nqi, hz]; simpa using s1
    have t2 : ‖qj * z * (p * q + q * p)‖ ≤ δ := by rw [norm_mul, norm_mul, nqj, hz, ← hδ]; simp
    have t3 : ‖qk * z * (p * (p * q + q * p) - (p * p + 1) * q)‖ ≤ 2 * δ := by
      rw [norm_mul, norm_mul, nqk, hz, one_mul, one_mul]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, hp, hq, one_mul, mul_one, ← hδ]; linarith
    linarith [norm_add₃_le (a := qi * z * (p * p + 1)) (b := qj * z * (p * q + q * p))
      (c := qk * z * (p * (p * q + q * p) - (p * p + 1) * q))]
  · rw [← hδ]
    refine key _ _ ?_
    rw [Gz_j]
    have t1 : ‖qj * z * (q * q + 1)‖ ≤ δ := by rw [norm_mul, norm_mul, nqj, hz]; simpa using s2
    have t2 : ‖qk * z * p * (q * q + 1)‖ ≤ δ := by rw [norm_mul, norm_mul, norm_mul, nqk, hz, hp]; simpa using s2
    linarith [norm_add_le (qj * z * (q * q + 1)) (qk * z * p * (q * q + 1))]

theorem near_sign {r : ℍ[ℝ]} {δ : ℝ} (hr : ‖r‖ = 1) (h1 : ‖qi * r - r * qi‖ ≤ δ) (h2 : ‖qj * r - r * qj‖ ≤ δ) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ‖r - (s : ℍ[ℝ])‖ ≤ δ := by
  have d0 : 0 ≤ δ := (norm_nonneg _).trans h1
  have a := nsq (qi * r - r * qi)
  have b := nsq (qj * r - r * qj)
  have a' := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have b' := pow_le_pow_left₀ (norm_nonneg _) h2 2
  rw [a] at a'
  rw [b] at b'
  simp [qi] at a'
  simp [qj] at b'
  have n := nsq r
  rw [hr] at n
  have im : r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2 ≤ δ ^ 2 / 2 := by nlinarith [sq_nonneg r.imK]
  rcases le_total 0 r.re with h | h
  · refine ⟨1, Or.inl rfl, abs_le_of_sq_le_sq' ?_ d0 |>.2⟩
    rw [nsq]; simp
    nlinarith
  · refine ⟨-1, Or.inr rfl, abs_le_of_sq_le_sq' ?_ d0 |>.2⟩
    rw [nsq]; simp
    nlinarith

end P4
