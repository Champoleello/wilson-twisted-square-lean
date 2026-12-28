import P4Uniform.YSpread

/-!
# Translations of the twisted torus

A translation by one step, corrected by the sign of the twist, maps the flat reference to a gauge transform of itself.
So a configuration may be translated before looking for a gauge close to the reference. In particular the curvature next to
the seams may be assumed not larger than twice its average.
-/

open Quaternion Finset

namespace P4.Tor
variable {n t : ℕ}

/-- A sign as a group element. -/
noncomputable def sgn (r : ℝ) : SU2 := if r = 1 then 1 else -1

theorem sgn_coe {r : ℝ} (h : r = 1 ∨ r = -1) : (sgn r : ℍ[ℝ]) = (r : ℍ[ℝ]) := by
  unfold sgn
  rcases h with h | h
  · rw [if_pos h, h]; simp
  · rw [if_neg (by rw [h]; norm_num), h]; simp

/-- Translation by one step in direction `i`, with the sign of the twist. -/
noncomputable def tl (i : Fin 3) (U : Fin 3 → Tx n t → SU2) (j : Fin 3) (x : Tx n t) : SU2 := sgn (eta i j x) * U j (x + es i)

theorem tl_coe (i : Fin 3) (U : Fin 3 → Tx n t → SU2) (j : Fin 3) (x : Tx n t) :
    (tl i U j x : ℍ[ℝ]) = (eta i j x : ℍ[ℝ]) * U j (x + es i) := by
  unfold tl; rw [Metric.unitSphere.coe_mul, sgn_coe (eta_sq i j x)]

theorem tw_sq (x : Tx n t) : tw x * tw x = 1 := by unfold tw; split_ifs <;> norm_num
theorem tw_2 (x : Tx n t) : tw (x + es 2) = tw x := by simp [tw, es]

theorem tw_or (x : Tx n t) : tw x = 1 ∨ tw x = -1 := by unfold tw; split_ifs <;> simp

/-- The signs of the twist after a translation. -/
theorem eta_tl (i j k : Fin 3) (x : Tx n t) (hjk : j ≠ k) :
    eta i j x * eta i k (x + es j) = eta j k (x + es i) * eta j k x * (eta i k x * eta i j (x + es k)) := by
  have b := tw_2 x
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first
    | exact absurd rfl hjk
    | (rcases tw_or x with a | a <;> rcases tw_or (x + es 0) with c | c <;> rcases tw_or (x + es 1) with d | d <;> simp [eta, a, b, c, d])

theorem Fd_tl (i j k : Fin 3) (U : Fin 3 → Tx n t → SU2) (x : Tx n t) (hjk : j ≠ k) : ‖Fd (tl i U) j k x‖ = ‖Fd U j k (x + es i)‖ := by
  have e1 : x + es j + es i = x + es i + es j := add_right_comm _ _ _
  have e2 : x + es k + es i = x + es i + es k := add_right_comm _ _ _
  obtain ⟨r, hr⟩ : ∃ r, r = eta i j x * eta i k (x + es j) := ⟨_, rfl⟩
  have r1 : r = 1 ∨ r = -1 := by
    rw [hr]; rcases eta_sq i j x with a | a <;> rcases eta_sq i k (x + es j) with b | b <;> rw [a, b] <;> norm_num
  have E := eta_tl i j k x hjk
  have q : eta j k x * (eta i k x * eta i j (x + es k)) = r * eta j k (x + es i) := by
    rw [hr, E]
    rcases eta_sq j k (x + es i) with a | a <;> rw [a] <;> ring
  have : Fd (tl i U) j k x = (r : ℍ[ℝ]) * Fd U j k (x + es i) := by
    unfold Fd
    rw [tl_coe, tl_coe, tl_coe, tl_coe, e1, e2, mul_sub, hr]
    have A : ∀ (a b : ℝ) (p q : ℍ[ℝ]), (a : ℍ[ℝ]) * p * ((b : ℍ[ℝ]) * q) = ((a * b : ℝ) : ℍ[ℝ]) * (p * q) := fun a b p q => by
      push_cast; rw [mul_assoc, ← mul_assoc p, ← Quaternion.coe_commutes b p]; noncomm_ring
    have B : ∀ (a b : ℝ) (p : ℍ[ℝ]), (a : ℍ[ℝ]) * ((b : ℍ[ℝ]) * p) = ((a * b : ℝ) : ℍ[ℝ]) * p := fun a b p => by push_cast; rw [mul_assoc]
    rw [A, A, B, B, q, hr]
  rw [this, norm_mul, Quaternion.norm_coe]
  rcases r1 with h | h <;> rw [h] <;> simp

variable [NeZero n] [NeZero t]

/-- The algebra of a translation at one link. -/
theorem tl_alg {a b c d p u q : ℍ[ℝ]} {r : ℝ} (na : ‖a‖ = 1) (nb : ‖b‖ = 1) (F : a * d = (r : ℍ[ℝ]) * (c * b)) :
    ‖star a * p * u * star (star b * q) * star d - 1‖ = ‖p * ((r : ℍ[ℝ]) * u) * star q * star c - 1‖ := by
  have z := ustar_mul na
  have w := umul_star nb
  have F' : star d = (r : ℍ[ℝ]) * (star b * star c * a) := by
    have := congrArg star F
    rw [star_mul, star_mul, star_mul, Quaternion.star_coe] at this
    calc star d = star d * (star a * a) := by rw [z, mul_one]
      _ = (star d * star a) * a := by noncomm_ring
      _ = _ := by rw [this, ← Quaternion.coe_commutes]; noncomm_ring
  have l1 : star a * p * u * star (star b * q) * star d - 1 = star a * (p * u * star q * (r : ℍ[ℝ]) * star c - 1) * a := by
    rw [star_mul, star_star, F']
    calc _ = star a * p * u * star q * (b * (r : ℍ[ℝ]) * star b) * star c * a - 1 := by noncomm_ring
      _ = star a * p * u * star q * (r : ℍ[ℝ]) * star c * a - star a * a := by
          rw [← Quaternion.coe_commutes, mul_assoc (r : ℍ[ℝ]), w, mul_one, z]
      _ = _ := by noncomm_ring
  have l2 : p * ((r : ℍ[ℝ]) * u) * star q * star c - 1 = p * u * star q * (r : ℍ[ℝ]) * star c - 1 := by
    rw [← Quaternion.coe_commutes r (p * u * star q), ← mul_assoc p, ← Quaternion.coe_commutes r p]; noncomm_ring
  rw [l1, l2, norm_mul, norm_mul, norm_star, na, one_mul, mul_one]

/-- A gauge for the translated configuration gives one for the original. -/
theorem tl_back (s : TSg) (i : Fin 3) (U : Fin 3 → Tx n t → SU2) (h : Tx n t → SU2) :
    ∃ k : Tx n t → SU2, Ds s (ga k U) = Ds s (ga h (tl i U)) := by
  obtain ⟨k, kx⟩ : ∃ k : Tx n t → SU2, ∀ y, (k y : ℍ[ℝ]) = star (Ar s.1 i (y - es i)) * h (y - es i) :=
    ⟨fun y => ⟨star (Ar s.1 i (y - es i)) * h (y - es i), by
      rw [mem_sphere_zero_iff_norm, norm_mul, norm_star, Ar_norm s.2, one_mul]; exact su_norm _⟩, fun _ => rfl⟩
  have pt : ∀ j x, ‖ul s (ga k U) j (x + es i) - 1‖ = ‖ul s (ga h (tl i U)) j x - 1‖ := fun j x => by
    have e1 : x + es i + es j - es i = x + es j := by abel
    rw [ul_ga, ul_ga, kx, kx, e1, add_sub_cancel_right, tl_coe]
    exact tl_alg (Ar_norm s.2 _ _) (Ar_norm s.2 _ _) (Ar_flat s.1 i j x)
  refine ⟨k, ?_⟩
  unfold Ds
  refine sum_congr rfl fun j _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight (es i))]
  exact sum_congr rfl fun x _ => congrArg (· ^ 2) (pt j x)

/-- Curvature density. -/
noncomputable def cd (U : Fin 3 → Tx n t → SU2) (x : Tx n t) : ℝ := ‖Fd U 0 1 x‖ ^ 2 + ‖Fd U 0 2 x‖ ^ 2 + ‖Fd U 1 2 x‖ ^ 2

theorem cd_nonneg (U : Fin 3 → Tx n t → SU2) (x : Tx n t) : 0 ≤ cd U x := by unfold cd; positivity

theorem cd_tot (U : Fin 3 → Tx n t → SU2) : ∑ x, cd U x = 2 * St U := by
  unfold cd St; rw [sum_add_distrib, sum_add_distrib]; ring

omit [NeZero n] [NeZero t] in
theorem cd_tl (i : Fin 3) (U : Fin 3 → Tx n t → SU2) (x : Tx n t) : cd (tl i U) x = cd U (x + es i) := by
  unfold cd; rw [Fd_tl _ _ _ _ _ (by decide), Fd_tl _ _ _ _ _ (by decide), Fd_tl _ _ _ _ _ (by decide)]

/-- Averages of the curvature over the two layers next to the seams, in units of the total. -/
noncomputable def ly (p q : Tx n t → Tx n t) (U : Fin 3 → Tx n t → SU2) : ℝ := ∑ x, (cd U (p x) + cd U (q x))

/-- Iterated translation. -/
noncomputable def tli (i : Fin 3) : ℕ → (Fin 3 → Tx n t → SU2) → Fin 3 → Tx n t → SU2
  | 0, U => U
  | k + 1, U => tl i (tli i k U)

omit [NeZero n] [NeZero t] in
theorem cd_tli (i : Fin 3) (k : ℕ) (U : Fin 3 → Tx n t → SU2) (x : Tx n t) : cd (tli i k U) x = cd U (x + k • es i) := by
  induction k generalizing x with
  | zero => simp [tli]
  | succ k ih => rw [tli, cd_tl, ih, succ_nsmul]; congr 1; abel

theorem tli_back (s : TSg) (i : Fin 3) (k : ℕ) (U : Fin 3 → Tx n t → SU2) (h : Tx n t → SU2) :
    ∃ g : Tx n t → SU2, Ds s (ga g U) = Ds s (ga h (tli i k U)) := by
  induction k generalizing h with
  | zero => exact ⟨h, rfl⟩
  | succ k ih =>
    obtain ⟨g, hg⟩ := tl_back s i (tli i k U) h
    obtain ⟨g', hg'⟩ := ih g
    exact ⟨g', hg'.trans hg⟩

/-- Some translation makes the layers next to a seam not worse than average. -/
theorem pick {m : ℕ} [NeZero m] (i : Fin 3) (U : Fin 3 → Tx n t → SU2) (p q : Tx n t → Tx n t)
    (hp : ∀ f : Tx n t → ℝ, ∑ k ∈ range m, ∑ x, f (p x + k • es i) = m * ∑ x, f x)
    (hq : ∀ f : Tx n t → ℝ, ∑ k ∈ range m, ∑ x, f (q x + k • es i) = m * ∑ x, f x) :
    ∃ k, ly p q (tli i k U) ≤ 2 * (2 * St U) := by
  by_contra h
  simp only [not_exists, not_le] at h
  have m0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have a := sum_lt_sum_of_nonempty (nonempty_range_iff.2 m0.ne') fun k (_ : k ∈ range m) => h k
  rw [sum_const, card_range, nsmul_eq_mul] at a
  have b : ∑ k ∈ range m, ly p q (tli i k U) = m * (2 * (2 * St U)) := by
    unfold ly
    simp only [cd_tli, sum_add_distrib]
    rw [hp (cd U), hq (cd U), cd_tot]; ring
  linarith

/-- Sum over a line in one direction. -/
theorem line_sum {m : ℕ} [NeZero m] (g : ZMod m → ℝ) (a : ZMod m) : ∑ k ∈ range m, g (a + (k : ZMod m)) = ∑ u, g u := by
  rw [sum_range_zmod fun u => g (a + u)]; exact Equiv.sum_comp (Equiv.addLeft a) g

omit [NeZero n] [NeZero t] in
theorem smul_es (k : ℕ) : (k • es 0 : Tx n t) = ((k : ZMod n), 0, 0) ∧ (k • es 1 : Tx n t) = (0, (k : ZMod n), 0) ∧
    (k • es 2 : Tx n t) = (0, 0, (k : ZMod t)) := by simp [es]

theorem avg0 (a0 : ZMod n) (f : Tx n t → ℝ) : ∑ k ∈ range n, ∑ x : Tx n t, f (((a0, x.2.1, x.2.2) : Tx n t) + k • es 0) = n * ∑ x, f x := by
  rw [sum_comm]
  have : ∀ x : Tx n t, ∑ k ∈ range n, f (((a0, x.2.1, x.2.2) : Tx n t) + k • es 0) = ∑ u, f (u, x.2) := fun x => by
    rw [← line_sum (fun u => f (u, x.2)) a0]
    obtain ⟨a, b, c⟩ := x
    exact sum_congr rfl fun k _ => by rw [(smul_es k).1]; simp
  rw [sum_congr rfl fun x _ => this x]
  simp only [Fintype.sum_prod_type, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  congr 1
  rw [sum_comm]
  have e := sum_tx f
  simp only [Fintype.sum_prod_type] at e
  exact (sum_congr rfl fun y _ => sum_comm).trans e.symm

theorem avg1 (a0 : ZMod n) (f : Tx n t → ℝ) : ∑ k ∈ range n, ∑ x : Tx n t, f (((x.1, a0, x.2.2) : Tx n t) + k • es 1) = n * ∑ x, f x := by
  rw [sum_comm]
  have : ∀ x : Tx n t, ∑ k ∈ range n, f (((x.1, a0, x.2.2) : Tx n t) + k • es 1) = ∑ u, f (x.1, u, x.2.2) := fun x => by
    rw [← line_sum (fun u => f (x.1, u, x.2.2)) a0]
    exact sum_congr rfl fun k _ => by rw [(smul_es k).2.1]; simp
  rw [sum_congr rfl fun x _ => this x]
  simp only [Fintype.sum_prod_type, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  exact sum_comm

theorem avg2 (a0 : ZMod t) (f : Tx n t → ℝ) : ∑ k ∈ range t, ∑ x : Tx n t, f (((x.1, x.2.1, a0) : Tx n t) + k • es 2) = t * ∑ x, f x := by
  rw [sum_comm]
  have : ∀ x : Tx n t, ∑ k ∈ range t, f (((x.1, x.2.1, a0) : Tx n t) + k • es 2) = ∑ u, f (x.1, x.2.1, u) := fun x => by
    rw [← line_sum (fun u => f (x.1, x.2.1, u)) a0]
    exact sum_congr rfl fun k _ => by rw [(smul_es k).2.2]; simp
  rw [sum_congr rfl fun x _ => this x]
  simp only [Fintype.sum_prod_type, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_sum]

/-- Translations across a layer do not change its total. -/
theorem ly_other (p q : Tx n t → Tx n t) (i : Fin 3) (k : ℕ) (U : Fin 3 → Tx n t → SU2)
    (hp : ∀ x, p x + es i = p (x + es i)) (hq : ∀ x, q x + es i = q (x + es i)) : ly p q (tli i k U) = ly p q U := by
  have gen : ∀ (p : Tx n t → Tx n t), (∀ x, p x + es i = p (x + es i)) → ∀ (k : ℕ) x, p x + k • es i = p (x + k • es i) := fun p hp k x => by
    induction k with
    | zero => simp
    | succ k ih => rw [succ_nsmul, ← add_assoc, ih, hp, add_assoc]
  have hp' := gen p hp k
  have hq' := gen q hq k
  unfold ly
  simp only [cd_tli, hp', hq']
  exact Equiv.sum_comp (Equiv.addRight (k • es i)) fun x => cd U (p x) + cd U (q x)

theorem St_tli (i : Fin 3) (k : ℕ) (U : Fin 3 → Tx n t → SU2) : St (tli i k U) = St U := by
  have : 2 * St (tli i k U) = 2 * St U := by
    rw [← cd_tot, ← cd_tot]; simp only [cd_tli]
    exact Equiv.sum_comp (Equiv.addRight (k • es i)) (cd U)
  linarith

/-- **A good translate.** The curvature on the six layers next to the seams is at most twice average. -/
theorem good_tl (U : Fin 3 → Tx n t → SU2) : ∃ U' : Fin 3 → Tx n t → SU2, St U' = St U ∧
    (∀ (s : TSg) (h : Tx n t → SU2), ∃ g : Tx n t → SU2, Ds s (ga g U) = Ds s (ga h U')) ∧
    ly p0N p00 U' ≤ 2 * (2 * St U) ∧ ly p1N p10 U' ≤ 2 * (2 * St U) ∧ ly p2N p20 U' ≤ 2 * (2 * St U) := by
  obtain ⟨k0, h0⟩ := pick (m := n) 0 U p0N p00 (avg0 (-1)) (avg0 0)
  obtain ⟨k1, h1⟩ := pick (m := n) 1 (tli 0 k0 U) p1N p10 (avg1 (-1)) (avg1 0)
  obtain ⟨k2, h2⟩ := pick (m := t) 2 (tli 1 k1 (tli 0 k0 U)) p2N p20 (avg2 (-1)) (avg2 0)
  simp only [St_tli] at h1 h2
  refine ⟨tli 2 k2 (tli 1 k1 (tli 0 k0 U)), by simp only [St_tli], fun s h => ?_, ?_, ?_, h2⟩
  · obtain ⟨g, hg⟩ := tli_back s 2 k2 _ h
    obtain ⟨g', hg'⟩ := tli_back s 1 k1 _ g
    obtain ⟨g'', hg''⟩ := tli_back s 0 k0 _ g'
    exact ⟨g'', hg''.trans (hg'.trans hg)⟩
  · rw [ly_other _ _ 2 _ _ (fun ⟨a, b, c⟩ => by simp [p0N, es]) fun ⟨a, b, c⟩ => by simp [p00, es],
      ly_other _ _ 1 _ _ (fun ⟨a, b, c⟩ => by simp [p0N, es]) fun ⟨a, b, c⟩ => by simp [p00, es]]
    exact h0
  · rw [ly_other _ _ 2 _ _ (fun ⟨a, b, c⟩ => by simp [p1N, es]) fun ⟨a, b, c⟩ => by simp [p10, es]]
    exact h1

end P4.Tor
