import P4Uniform.TTorus

/-!
# The fourth power of a field on the twisted torus

Every colour is antiperiodic in one of the two twisted directions, so there are no constants and
`‖f‖₄⁴ ≤ 6 ‖f‖₂² (‖D₁ f‖₂² + ‖D₂ f‖₂²)` uniformly in the sides.
-/

open Quaternion Finset

namespace P4
variable {n t : ℕ} [NeZero n] [NeZero t]

theorem sum_tx (F : Tx n t → ℝ) : ∑ x, F x = ∑ z, ∑ a, ∑ b, F (a, b, z) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rw [sum_congr rfl fun a _ => sum_comm, sum_comm]

theorem sum_mul_le_mul {ι : Type*} [Fintype ι] {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    ∑ i, a i * b i ≤ (∑ i, a i) * ∑ i, b i := by
  rw [sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (single_le_sum (fun j _ => hb j) (mem_univ i)) (ha i)

theorem conj_i (q : ℍ[ℝ]) : qi * q * star qi = ⟨q.re, q.imI, -q.imJ, -q.imK⟩ := by ext <;> simp [qi]
theorem conj_j (q : ℍ[ℝ]) : qj * q * star qj = ⟨q.re, -q.imI, q.imJ, -q.imK⟩ := by ext <;> simp [qj]

theorem T0_ap (s : TSg) (f : Fld n t) (a b : ZMod n) (z : ZMod t) :
    Ts s 0 f (a, b, z) = ⟨(f (a + 1, b, z)).re, (f (a + 1, b, z)).imI, sw a * (f (a + 1, b, z)).imJ, sw a * (f (a + 1, b, z)).imK⟩ := by
  rw [Ts_ap]
  have : ((a, b, z) : Tx n t) + es 0 = (a + 1, b, z) := by simp [es]
  rw [this]
  simp only [Ar, Matrix.cons_val_zero, sw]
  split_ifs
  · rw [conj_i]; ext <;> simp
  · ext <;> simp

theorem T1_ap (s : TSg) (f : Fld n t) (a b : ZMod n) (z : ZMod t) :
    Ts s 1 f (a, b, z) = ⟨(f (a, b + 1, z)).re, sw b * (f (a, b + 1, z)).imI, (f (a, b + 1, z)).imJ, sw b * (f (a, b + 1, z)).imK⟩ := by
  rw [Ts_ap]
  have : ((a, b, z) : Tx n t) + es 1 = (a, b + 1, z) := by simp [es]
  rw [this]
  simp only [Ar, Matrix.cons_val_one, Matrix.cons_val_zero, sw]
  split_ifs
  · rw [conj_j]; ext <;> simp
  · ext <;> simp

theorem tfour_le (s : TSg) (f : Fld n t) (h : ∀ x, (f x).re = 0) :
    ∑ x, ‖f x‖ ^ 4 ≤ 6 * ‖f‖ ^ 2 * (‖Ts s 0 f - f‖ ^ 2 + ‖Ts s 1 f - f‖ ^ 2) := by
  obtain ⟨g, hg⟩ : ∃ g : Fin 3 → ZMod t → ZMod n → ZMod n → ℝ,
    g = fun c z a b => (![(f (a, b, z)).imI, (f (a, b, z)).imJ, (f (a, b, z)).imK] : Fin 3 → ℝ) c := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Fin 3 → ZMod t → ℝ, A = fun c z => ∑ a, ∑ b, g c z a b ^ 2 := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : Fin 3 → ZMod n → ℝ, σ = ![fun _ => 1, sw, sw] := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : Fin 3 → ZMod n → ℝ, τ = ![sw, fun _ => 1, sw] := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Fin 3 → ZMod t → ℝ, B = fun c z => ∑ a, ∑ b, (σ c a * g c z (a + 1) b - g c z a b) ^ 2
      + ∑ a, ∑ b, (τ c b * g c z a (b + 1) - g c z a b) ^ 2 := ⟨_, rfl⟩
  have A0 : ∀ c z, 0 ≤ A c z := fun c z => hA ▸ sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have B0 : ∀ c z, 0 ≤ B c z := fun c z => hB ▸ add_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  have L : ∀ c z, ∑ a, ∑ b, g c z a b ^ 4 ≤ 2 * (A c z * B c z) := fun c z => by
    rw [hA, hB]; dsimp only
    rw [← mul_assoc]
    fin_cases c
    · have := lady (fun _ => 1) (fun _ => abs_one) fun b a => g 0 z a b
      rw [sum_comm, sum_comm (f := fun b a => g 0 z a b ^ 2),
        sum_comm (f := fun b a => (sw b * g 0 z a (b + 1) - g 0 z a b) ^ 2),
        sum_comm (f := fun b a => ((1 : ℝ) * g 0 z (a + 1) b - g 0 z a b) ^ 2)] at this
      rw [hσ, hτ]
      simp only [Fin.zero_eta, Matrix.cons_val_zero]
      rwa [add_comm (∑ a, ∑ b, ((1 : ℝ) * g 0 z (a + 1) b - g 0 z a b) ^ 2)]
    · rw [hσ, hτ]
      simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact lady (fun _ => 1) (fun _ => abs_one) (g 1 z)
    · rw [hσ, hτ]
      simp only [Fin.reduceFinMk, Matrix.cons_val]
      exact lady sw sw_abs (g 2 z)
  have N : ‖f‖ ^ 2 = ∑ p : Fin 3 × ZMod t, A p.1 p.2 := by
    rw [nrm2, sum_tx, Fintype.sum_prod_type_right, hA]
    refine sum_congr rfl fun z _ => ?_
    simp only [Fin.sum_univ_three, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [nsq, h, hg]; simp
  have M : ‖Ts s 0 f - f‖ ^ 2 + ‖Ts s 1 f - f‖ ^ 2 = ∑ p : Fin 3 × ZMod t, B p.1 p.2 := by
    rw [nrm2, nrm2, sum_tx, sum_tx, Fintype.sum_prod_type_right, hB, ← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    rw [sum_add_distrib]
    congr 1
    · simp only [Fin.sum_univ_three, ← sum_add_distrib]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      rw [PiLp.sub_apply, T0_ap, nsq, hg, hσ]; simp [h]
    · simp only [Fin.sum_univ_three, ← sum_add_distrib]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      rw [PiLp.sub_apply, T1_ap, nsq, hg, hτ]; simp [h]
  have F : ∑ x, ‖f x‖ ^ 4 ≤ 3 * ∑ p : Fin 3 × ZMod t, ∑ a, ∑ b, g p.1 p.2 a b ^ 4 := by
    rw [sum_tx, Fintype.sum_prod_type_right, mul_sum]
    refine sum_le_sum fun z _ => ?_
    simp only [Fin.sum_univ_three, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    have : ‖f (a, b, z)‖ ^ 4 = (‖f (a, b, z)‖ ^ 2) ^ 2 := by ring
    rw [this, nsq, h, hg]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    nlinarith [sq_nonneg ((f (a, b, z)).imI ^ 2 - (f (a, b, z)).imJ ^ 2), sq_nonneg ((f (a, b, z)).imI ^ 2 - (f (a, b, z)).imK ^ 2),
      sq_nonneg ((f (a, b, z)).imJ ^ 2 - (f (a, b, z)).imK ^ 2)]
  have G : ∑ p : Fin 3 × ZMod t, ∑ a, ∑ b, g p.1 p.2 a b ^ 4 ≤ 2 * ((∑ p : Fin 3 × ZMod t, A p.1 p.2) * ∑ p : Fin 3 × ZMod t, B p.1 p.2) :=
    (sum_le_sum fun p _ => L p.1 p.2).trans (by
      rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (sum_mul_le_mul (fun p => A0 _ _) fun p => B0 _ _) two_pos.le)
  rw [N, M]; linarith

end P4
