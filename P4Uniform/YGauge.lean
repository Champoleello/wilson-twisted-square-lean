import P4Uniform.YSum

/-!
# Transverse gauge with threshold `t² S`

The holonomies of the comb gauge are spread along the three directions, one after the other.
-/

open Quaternion Finset

namespace P4.Tor
variable {n t : ℕ} [NeZero n] [NeZero t]

/-- Sum of the curvature over a plane. -/
noncomputable def Pl (U : Fin 3 → Tx n t → SU2) (x : Tx n t) : ℝ := Q1 (Q0 (dd U)) x
noncomputable def qu (U : Fin 3 → Tx n t → SU2) (x : Tx n t) : ℝ := Q0 (dd U) x
noncomputable def Ru (U : Fin 3 → Tx n t → SU2) (x : Tx n t) : ℝ := Q1 (fun x => dd U (p00 x)) x

section
variable {U : Fin 3 → Tx n t → SU2}

theorem qu_nn (x : Tx n t) : 0 ≤ qu U x := Q0_nonneg (dd_nonneg U) x
theorem Ru_nn (x : Tx n t) : 0 ≤ Ru U x := Q1_nonneg (fun _ => dd_nonneg U _) x
theorem Pl_nn (x : Tx n t) : 0 ≤ Pl U x := Q1_nonneg (Q0_nonneg (dd_nonneg U)) x
theorem dd_qu (x : Tx n t) : dd U x ≤ qu U x := single_le_sum (f := fun u => dd U (u, x.2)) (fun _ _ => dd_nonneg _ _) (mem_univ x.1)
theorem qu_Pl (x : Tx n t) : qu U x ≤ Pl U x :=
  single_le_sum (f := fun v : ZMod n => Q0 (dd U) (x.1, v, x.2.2)) (fun _ _ => Q0_nonneg (dd_nonneg U) _) (mem_univ x.2.1)
theorem Ru_Pl (x : Tx n t) : Ru U x ≤ Pl U x := sum_le_sum fun v _ => dd_qu (U := U) (0, v, x.2.2)

end

/-- **The three spreads.** -/
theorem three_spreads {U : Fin 3 → Tx n t → SU2} {r : ℝ} (G : Good U r) (hr : r ≤ 1 / 10000) :
    ∃ (s : TSg) (h : Tx n t → SU2) (B0 B1 : Tx n t → ℝ), 
      B0 = (fun x => 280 * (1 / n * K0 U) + 280 * (1 / n * Pl U x) + 2 * dd U (p1N x)) ∧
      B1 = (fun x => 7 * qu U x + 392 * (1 / n * K0 U) + 14 * (1 / n * qu U (p1N x))) ∧
      (∀ x, bd s (ga h U) 0 x ≤ B0 x + 2 * (dd U (p2N x) + B0 (p2N x) + B0 (p20 x))) ∧
      (∀ x, bd s (ga h U) 1 x ≤ B1 x + 2 * (dd U (p2N x) + B1 (p2N x) + B1 (p20 x))) ∧
      (∀ x, bd s (ga h U) 2 x ≤ 7 * (qu U x + 2 * qu U (p1N x) + 2 * qu U (p10 x) + 5 * Ru U x) + 2 * dd U (p1N x)
        + 2 / t * (980 * K0 U + 7 * (qu U (p2N x) + 2 * qu U (p1N (p2N x)) + 2 * qu U (p10 (p2N x)) + 5 * Ru U (p2N x)) + 2 * dd U (p1N (p2N x)))) := by
  obtain ⟨s, h, c0, c1, c2⟩ := comb_local U
  obtain ⟨V, hV⟩ : ∃ V, V = ga h U := ⟨_, rfl⟩
  rw [← hV] at c0 c1 c2
  have FV : ∀ i j x, ‖Fd V i j x‖ = ‖Fd U i j x‖ := fun i j x => by rw [hV, Fd_ga]
  obtain ⟨K, hK⟩ : ∃ K, K = K0 U := ⟨_, rfl⟩
  have K5 := (K0_le G).1
  have K0' := K0_nonneg U
  rw [← hK] at c0 c1 c2 K5 K0' ⊢
  have r0 := G.r0
  have pl : ∀ x, Pl U x ≤ r := fun x => plane_le G x.2.2
  have n0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have t0 : (0 : ℝ) < t := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne t)
  have a0 : ∀ x, bd s V 0 x ≤ if x.1.val + 1 = n then 28 * (K + Pl U x) else 0 := fun x => by
    refine (c0 x).trans ?_
    have : Lp U x.2.2 ≤ Pl U x := sum_le_sum fun v _ => sum_le_sum fun u _ => dd_01 U _
    split_ifs
    · linarith
    · exact le_rfl
  have a1 : ∀ x, bd s V 1 x ≤ (if x.2.1.val + 1 = n then 28 * K else 0) + qu U x := fun x =>
    (c1 x).trans (add_le_add le_rfl (sum_le_sum fun u _ => dd_01 U _))
  have a2 : ∀ x, bd s V 2 x ≤ (if x.2.2.val + 1 = t then 28 * K else 0) + qu U x + Ru U x := fun x =>
    (c2 x).trans (add_le_add (add_le_add le_rfl (sum_le_sum fun u _ => dd_02 U _)) (sum_le_sum fun u _ => dd_12 U _))
  -- first direction
  obtain ⟨k, e0, e1⟩ := spread (dir0 (n := n) (t := t) s) V fun x => by
    refine (a0 _).trans ?_
    have := pl (p0N x)
    split_ifs <;> linarith
  obtain ⟨V1, hV1⟩ : ∃ V1, V1 = ga k V := ⟨_, rfl⟩
  rw [← hV1] at e0 e1
  have F1 : ∀ i j x, ‖Fd V1 i j x‖ = ‖Fd U i j x‖ := fun i j x => by rw [hV1, Fd_ga, FV]
  have b0 : ∀ x, bd s V1 0 x ≤ 2 / n * (28 * (K + Pl U x)) := fun x => by
    refine (e0 x).trans ?_
    have p : bd s V 0 (p0N x) ≤ 28 * (K + Pl U x) := by
      refine (a0 _).trans ?_
      rw [if_pos (show (p0N x).1.val + 1 = n from val_neg_one')]; exact le_rfl
    have q : (if x.1.val + 1 = n then 0 else bd s V 0 x) ≤ 0 := by
      split_ifs with w
      · exact le_rfl
      · have := a0 x; rwa [if_neg w] at this
    have := mul_le_mul_of_nonneg_left p (by positivity : (0:ℝ) ≤ 2 / n)
    linarith
  have b1 : ∀ x, bd s V1 1 x ≤ 7 * ((if x.2.1.val + 1 = n then 28 * K else 0) + qu U x) := fun x => by
    have h := e1 1 (by decide) x
    have p := a1 x
    have q : bd s V 1 (p0N x) ≤ _ := a1 (p0N x)
    have q' : bd s V 1 (p00 x) ≤ _ := a1 (p00 x)
    have f : ‖Fd V 0 1 (p0N x)‖ ≤ qu U x := by rw [FV]; exact (dd_01 U _).trans (dd_qu (p0N x))
    have z : 0 ≤ (if x.2.1.val + 1 = n then 28 * K else 0) := by split_ifs <;> linarith
    change _ ≤ (if x.2.1.val + 1 = n then 28 * K else 0) + qu U x at q
    change _ ≤ (if x.2.1.val + 1 = n then 28 * K else 0) + qu U x at q'
    linarith
  have b2 : ∀ x, bd s V1 2 x ≤ 7 * ((if x.2.2.val + 1 = t then 28 * K else 0) + qu U x + Ru U x) := fun x => by
    have h := e1 2 (by decide) x
    have p := a2 x
    have q : bd s V 2 (p0N x) ≤ _ := a2 (p0N x)
    have q' : bd s V 2 (p00 x) ≤ _ := a2 (p00 x)
    have f : ‖Fd V 0 2 (p0N x)‖ ≤ qu U x := by rw [FV]; exact (dd_02 U _).trans (dd_qu (p0N x))
    have z : 0 ≤ (if x.2.2.val + 1 = t then 28 * K else 0) := by split_ifs <;> linarith
    have z' := Ru_nn (U := U) x
    change _ ≤ (if x.2.2.val + 1 = t then 28 * K else 0) + qu U x + Ru U x at q
    change _ ≤ (if x.2.2.val + 1 = t then 28 * K else 0) + qu U x + Ru U x at q'
    linarith
  -- second direction
  obtain ⟨k', g0, g1⟩ := spread (dir1 (n := n) (t := t) s) V1 fun x => by
    refine (b1 _).trans ?_
    have := (qu_Pl (U := U) (p1N x)).trans (pl (p1N x))
    split_ifs <;> linarith
  obtain ⟨V2, hV2⟩ : ∃ V2, V2 = ga k' V1 := ⟨_, rfl⟩
  rw [← hV2] at g0 g1
  have F2 : ∀ i j x, ‖Fd V2 i j x‖ = ‖Fd U i j x‖ := fun i j x => by rw [hV2, Fd_ga, F1]
  obtain ⟨B0, hB0⟩ : ∃ B0 : Tx n t → ℝ, B0 = fun x => 280 * (1 / n * K) + 280 * (1 / n * Pl U x) + 2 * dd U (p1N x) := ⟨_, rfl⟩
  obtain ⟨B1, hB1⟩ : ∃ B1 : Tx n t → ℝ, B1 = fun x => 7 * qu U x + 392 * (1 / n * K) + 14 * (1 / n * qu U (p1N x)) := ⟨_, rfl⟩
  have d0 : ∀ x, bd s V2 0 x ≤ B0 x := fun x => by
    have h := g1 0 (by decide) x
    have q : bd s V1 0 (p1N x) ≤ 2 / n * (28 * (K + Pl U x)) := b0 (p1N x)
    have q' : bd s V1 0 (p10 x) ≤ 2 / n * (28 * (K + Pl U x)) := b0 (p10 x)
    have f : ‖Fd V1 1 0 (p1N x)‖ ≤ dd U (p1N x) := by rw [F1]; exact dd_10 U _
    have e : 5 * (2 / n * (28 * (K + Pl U x))) = 280 * (1 / n * K) + 280 * (1 / n * Pl U x) := by ring
    rw [hB0]; dsimp only
    linarith [b0 x]
  have d1 : ∀ x, bd s V2 1 x ≤ B1 x := fun x => by
    have h := g0 x
    have q : (if x.2.1.val + 1 = n then 0 else bd s V1 1 x) ≤ 7 * qu U x := by
      split_ifs with w
      · linarith [qu_nn (U := U) x]
      · have := b1 x; rw [if_neg w] at this; linarith
    have p : bd s V1 1 (p1N x) ≤ 7 * (28 * K + qu U (p1N x)) := by
      refine (b1 _).trans ?_
      rw [if_pos (show (p1N x).2.1.val + 1 = n from val_neg_one')]
    have := mul_le_mul_of_nonneg_left p (by positivity : (0:ℝ) ≤ 2 / n)
    have e : 2 / n * (7 * (28 * K + qu U (p1N x))) = 392 * (1 / n * K) + 14 * (1 / n * qu U (p1N x)) := by ring
    rw [hB1]; dsimp only
    linarith
  have d2 : ∀ x, bd s V2 2 x ≤ 35 * (if x.2.2.val + 1 = t then 28 * K else 0)
      + 7 * (qu U x + 2 * qu U (p1N x) + 2 * qu U (p10 x) + 5 * Ru U x) + 2 * dd U (p1N x) := fun x => by
    have h := g1 2 (by decide) x
    have q : bd s V1 2 (p1N x) ≤ 7 * ((if x.2.2.val + 1 = t then 28 * K else 0) + qu U (p1N x) + Ru U x) := b2 (p1N x)
    have q' : bd s V1 2 (p10 x) ≤ 7 * ((if x.2.2.val + 1 = t then 28 * K else 0) + qu U (p10 x) + Ru U x) := b2 (p10 x)
    have f : ‖Fd V1 1 2 (p1N x)‖ ≤ dd U (p1N x) := by rw [F1]; exact dd_12 U _
    linarith [b2 x]
  -- third direction
  obtain ⟨k'', l0, l1⟩ := spread (dir2 (n := n) (t := t) s) V2 fun x => by
    refine (d2 _).trans ?_
    have h1 := (qu_Pl (U := U) (p2N x)).trans (pl _)
    have h2 := (qu_Pl (U := U) (p1N (p2N x))).trans (pl _)
    have h3 := (qu_Pl (U := U) (p10 (p2N x))).trans (pl _)
    have h4 := (Ru_Pl (U := U) (p2N x)).trans (pl _)
    have h5 := (dd_qu (U := U) (p1N (p2N x))).trans h2
    split_ifs <;> linarith
  refine ⟨s, k'' * k' * k * h, B0, B1, hB0, hB1, ?_⟩
  have W : ga (k'' * k' * k * h) U = ga k'' V2 := by rw [hV2, hV1, hV, ga_ga, ga_ga, ga_ga]
  rw [W]
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
  · have h := l1 0 (by decide) x
    have f : ‖Fd V2 2 0 (p2N x)‖ ≤ dd U (p2N x) := by rw [F2]; exact dd_20 U _
    linarith [d0 x, d0 (p2N x), d0 (p20 x)]
  · have h := l1 1 (by decide) x
    have f : ‖Fd V2 2 1 (p2N x)‖ ≤ dd U (p2N x) := by rw [F2]; exact dd_21 U _
    linarith [d1 x, d1 (p2N x), d1 (p20 x)]
  · have h := l0 x
    have q : (if x.2.2.val + 1 = t then 0 else bd s V2 2 x) ≤ 7 * (qu U x + 2 * qu U (p1N x) + 2 * qu U (p10 x) + 5 * Ru U x) + 2 * dd U (p1N x) := by
      split_ifs with w
      · linarith [qu_nn (U := U) x, qu_nn (U := U) (p1N x), qu_nn (U := U) (p10 x), Ru_nn (U := U) x, dd_nonneg U (p1N x)]
      · have := d2 x; rw [if_neg w] at this; linarith
    have p := d2 (p2N x)
    rw [if_pos (show (p2N x).2.2.val + 1 = t from val_neg_one')] at p
    have := mul_le_mul_of_nonneg_left p (by positivity : (0:ℝ) ≤ 2 / t)
    refine h.trans ((add_le_add q this).trans (le_of_eq ?_))
    ring

/-- A nonnegative function of size at most `c r`. -/
def Bn (r : ℝ) (f : Tx n t → ℝ) (c : ℝ) : Prop := (∀ x, 0 ≤ f x) ∧ nm f ≤ c * r

theorem Bn.add {r : ℝ} {f g : Tx n t → ℝ} {a b : ℝ} (hf : Bn r f a) (hg : Bn r g b) : Bn r (fun x => f x + g x) (a + b) :=
  ⟨fun x => add_nonneg (hf.1 x) (hg.1 x), (nm_add f g).trans (by linarith [hf.2, hg.2])⟩

theorem Bn.mul {r : ℝ} {f : Tx n t → ℝ} {a : ℝ} (k : ℝ) (hk : 0 ≤ k) (hf : Bn r f a) : Bn r (fun x => k * f x) (k * a) :=
  ⟨fun x => mul_nonneg hk (hf.1 x), by rw [nm_mul hk, mul_assoc]; exact mul_le_mul_of_nonneg_left hf.2 hk⟩

section
variable {U : Fin 3 → Tx n t → SU2} {r : ℝ} (G : Good U r)
include G

theorem at_d {p : Tx n t → Tx n t} (h : ∑ x, cd U (p x) ≤ 2 * (2 * St U)) : Bn r (fun x => dd U (p x)) 2 := by
  refine ⟨fun x => dd_nonneg _ _, le_trans ?_ (sm_of G (sq1 p h))⟩
  exact le_mul_of_one_le_left (nm_nonneg _) one_n

theorem at_dd {p : Tx n t → Tx n t} (h : ∑ x, cd U (p x) ≤ n * (2 * (2 * St U))) : Bn r (fun x => dd U (p x)) 2 :=
  ⟨fun x => dd_nonneg _ _, db_of G (by simpa only [dd_sq] using h)⟩

theorem at_q {p : Tx n t → Tx n t} (h : ∑ x, cd U (p x) ≤ 2 * (2 * St U)) (e : ∀ x, qu U (p x) = Q0 (fun x => dd U (p x)) x) :
    Bn r (fun x => qu U (p x)) 2 := by
  refine ⟨fun x => qu_nn _, ?_⟩
  simp only [e]; exact (nm_Q0 _).trans (sm_of G (sq1 p h))

theorem at_qd {p : Tx n t → Tx n t} (h : ∑ x, cd U (p x) ≤ n * (2 * (2 * St U))) (e : ∀ x, qu U (p x) = Q0 (fun x => dd U (p x)) x) :
    Bn r (fun x => 1 / n * qu U (p x)) 2 := by
  have n0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos one_n
  refine ⟨fun x => mul_nonneg (by positivity) (qu_nn _), ?_⟩
  rw [nm_mul (by positivity)]
  simp only [e]
  refine (mul_le_mul_of_nonneg_left (nm_Q0 _) (by positivity)).trans ?_
  rw [← mul_assoc, one_div_mul_cancel n0.ne', one_mul]; exact (at_dd G h).2

theorem at_P {p : Tx n t → Tx n t} (h : ∑ x, cd U (p x) ≤ 2 * (2 * St U)) (e : ∀ x, Pl U (p x) = Q1 (Q0 (fun x => dd U (p x))) x) :
    Bn r (fun x => 1 / n * Pl U (p x)) 2 := by
  have n0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos one_n
  refine ⟨fun x => mul_nonneg (by positivity) (Pl_nn _), ?_⟩
  rw [nm_mul (by positivity)]
  simp only [e]
  refine (mul_le_mul_of_nonneg_left ((nm_Q1 _).trans (mul_le_mul_of_nonneg_left (nm_Q0 _) n0.le)) (by positivity)).trans ?_
  rw [← mul_assoc, one_div_mul_cancel n0.ne', one_mul]; exact sm_of G (sq1 p h)

theorem at_K : Bn r (fun _ : Tx n t => 1 / (n : ℝ) * K0 U) 5 := by
  have n0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos one_n
  refine ⟨fun x => mul_nonneg (by positivity) (K0_nonneg _), ?_⟩
  rw [nm_mul (by positivity) fun _ => K0 U]
  refine (mul_le_mul_of_nonneg_left (K0_le G).2 (by positivity)).trans (le_of_eq ?_)
  rw [← mul_assoc, one_div_mul_cancel n0.ne', one_mul]

theorem at_R : Bn r (Ru U) 2 := ⟨Ru_nn, (nm_Q1 _).trans (sm_of G (sq1 p00 (lay G).1.2))⟩

theorem at_Rd : Bn r (fun x => 1 / n * Ru U (p2N x)) 2 := by
  have n0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos one_n
  refine ⟨fun x => mul_nonneg (by positivity) (Ru_nn _), ?_⟩
  rw [nm_mul (by positivity)]
  refine (mul_le_mul_of_nonneg_left (nm_Q1 fun x => dd U (p00 (p2N x))) (by positivity)).trans ?_
  rw [← mul_assoc, one_div_mul_cancel n0.ne', one_mul]
  refine (at_dd G (p := fun x => p00 (p2N x)) ?_).2
  exact (layer0 0 fun x => cd_nonneg U (p2N x)).trans (mul_le_mul_of_nonneg_left (lay G).2.2.1 n0.le)

omit G in
theorem dbl (b0 : ZMod n) {q : Tx n t → Tx n t} (h : ∑ x, cd U (q x) ≤ 2 * (2 * St U)) :
    ∑ x : Tx n t, cd U (q (x.1, b0, x.2.2)) ≤ n * (2 * (2 * St U)) :=
  (layer1 b0 fun x => cd_nonneg U (q x)).trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))

/-- **A first gauge at distance `t² S`.** -/
theorem gauge_good (hr : r ≤ 1 / 10000) : ∃ (s : TSg) (h : Tx n t → SU2), Ds s (ga h U) ≤ 400000000 * r ^ 2 := by
  obtain ⟨s, h, B0, B1, hB0, hB1, u0, u1, u2⟩ := three_spreads G hr
  refine ⟨s, h, ?_⟩
  have n0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos one_n
  have t0 : (0 : ℝ) < t := lt_of_lt_of_le one_pos one_n
  obtain ⟨-, ⟨y1, y1'⟩, y2, y2'⟩ := lay G
  have z := lay_id G
  have B0b : ∀ q : Tx n t → Tx n t, ∑ x, cd U (q x) ≤ 2 * (2 * St U) → (∀ x, Pl U (q x) = Q1 (Q0 (fun x => dd U (q x))) x) →
      Bn r (fun x => dd U (p1N (q x))) 2 → Bn r (fun x => B0 (q x)) 1964 := fun q h1 h2 h3 => by
    have := (((at_K G).mul 280 (by norm_num)).add ((at_P G h1 h2).mul 280 (by norm_num))).add (h3.mul 2 (by norm_num))
    rw [hB0]; norm_num at this ⊢; exact this
  have B1b : ∀ q : Tx n t → Tx n t, ∑ x, cd U (q x) ≤ 2 * (2 * St U) → (∀ x, qu U (q x) = Q0 (fun x => dd U (q x)) x) →
      Bn r (fun x => 1 / n * qu U (p1N (q x))) 2 → Bn r (fun x => B1 (q x)) 2002 := fun q h1 h2 h3 => by
    have := (((at_q G h1 h2).mul 7 (by norm_num)).add ((at_K G).mul 392 (by norm_num))).add (h3.mul 14 (by norm_num))
    rw [hB1]; norm_num at this ⊢; exact this
  have w1 : ∑ x, cd U (p1N x) ≤ n * (2 * (2 * St U)) := dbl (-1) (q := id) z
  have w2 : ∑ x, cd U (p1N (p2N x)) ≤ n * (2 * (2 * St U)) := dbl (-1) (q := p2N) y2
  have w3 : ∑ x, cd U (p1N (p20 x)) ≤ n * (2 * (2 * St U)) := dbl (-1) (q := p20) y2'
  have w4 : ∑ x, cd U (p10 (p2N x)) ≤ n * (2 * (2 * St U)) := dbl 0 (q := p2N) y2
  have m0 : nm (bd s (ga h U) 0) ≤ 11000 * r := by
    have := (B0b id z (fun _ => rfl) (at_dd G w1)).add ((((at_d G y2).add (B0b p2N y2 (fun _ => rfl) (at_dd G w2))).add
      (B0b p20 y2' (fun _ => rfl) (at_dd G w3))).mul 2 (by norm_num))
    refine (nm_mono (fun x => bd_nonneg _ _ _ _) u0).trans (this.2.trans ?_)
    exact mul_le_mul_of_nonneg_right (by norm_num) G.r0
  have m1 : nm (bd s (ga h U) 1) ≤ 11000 * r := by
    have := (B1b id z (fun _ => rfl) (at_qd G w1 fun _ => rfl)).add ((((at_d G y2).add (B1b p2N y2 (fun _ => rfl) (at_qd G w2 fun _ => rfl))).add
      (B1b p20 y2' (fun _ => rfl) (at_qd G w3 fun _ => rfl))).mul 2 (by norm_num))
    refine (nm_mono (fun x => bd_nonneg _ _ _ _) u1).trans (this.2.trans ?_)
    exact mul_le_mul_of_nonneg_right (by norm_num) G.r0
  have m2 : nm (bd s (ga h U) 2) ≤ 11000 * r := by
    have a := (((((at_q G (p := id) z fun _ => rfl).add ((at_q G y1 fun _ => rfl).mul 2 (by norm_num))).add
      ((at_q G y1' fun _ => rfl).mul 2 (by norm_num))).add ((at_R G).mul 5 (by norm_num))).mul 7 (by norm_num)).add ((at_d G y1).mul 2 (by norm_num))
    have qn : Bn r (fun x => 1 / n * qu U (p2N x)) 2 := at_qd G (y2.trans (le_mul_of_one_le_left (by linarith [St0 (U := U)]) one_n)) fun _ => rfl
    have dn : Bn r (fun x => 1 / n * dd U (p1N (p2N x))) 2 := by
      have := (at_dd G w2).mul (1 / n) (by positivity)
      refine ⟨this.1, this.2.trans ?_⟩
      have : 1 / (n : ℝ) ≤ 1 := (div_le_one n0).2 one_n
      nlinarith [G.r0]
    have b := (((at_K G).mul 980 (by norm_num)).add ((((qn.add ((at_qd G w2 fun _ => rfl).mul 2 (by norm_num))).add
      ((at_qd G w4 fun _ => rfl).mul 2 (by norm_num))).add ((at_Rd G).mul 5 (by norm_num))).mul 7 (by norm_num))).add (dn.mul 2 (by norm_num))
    have c := a.add (b.mul 2 (by norm_num))
    refine (nm_mono (fun x => bd_nonneg _ _ _ _) fun x => (u2 x).trans (add_le_add le_rfl ?_)).trans (c.2.trans ?_)
    · have p : 0 ≤ 980 * K0 U + 7 * (qu U (p2N x) + 2 * qu U (p1N (p2N x)) + 2 * qu U (p10 (p2N x)) + 5 * Ru U (p2N x)) + 2 * dd U (p1N (p2N x)) := by
        linarith [K0_nonneg U, qu_nn (U := U) (p2N x), qu_nn (U := U) (p1N (p2N x)), qu_nn (U := U) (p10 (p2N x)), Ru_nn (U := U) (p2N x), dd_nonneg U (p1N (p2N x))]
      have q : 2 / (t : ℝ) ≤ 2 / n := div_le_div_of_nonneg_left (by norm_num) n0 G.nt
      refine (mul_le_mul_of_nonneg_right q p).trans (le_of_eq ?_)
      ring
    · exact mul_le_mul_of_nonneg_right (by norm_num) G.r0
  have sq : ∀ i, nm (bd s (ga h U) i) ≤ 11000 * r → ∑ x, ‖ul s (ga h U) i x - 1‖ ^ 2 ≤ (11000 * r) ^ 2 := fun i hi => by
    have := pow_le_pow_left₀ (nm_nonneg _) hi 2
    rwa [nm_sq] at this
  unfold Ds
  rw [Fin.sum_univ_three]
  nlinarith [sq 0 m0, sq 1 m1, sq 2 m2, sq_nonneg r]

end

/-- **Transverse gauge on the twisted torus, with threshold `t² S`.** -/
theorem torus_gauge5 (U : Fin 3 → Tx n t → SU2) (hnt : n ≤ t) (hS : (t : ℝ) ^ 2 * St U ≤ 1 / 400000000000) :
    ∃ (s : TSg) (h : Tx n t → SU2),
      Ds s (ga h U) ≤ 1 / 400 ∧
      ∑ i, ((Ts s i).symm (vl s (ga h U) i) - vl s (ga h U) i) = 0 ∧
      ∑ i, ∑ j, ‖Ts s i (vl s (ga h U) j) - vl s (ga h U) j‖ ^ 2 ≤ 8 * St U := by
  obtain ⟨U', e, back, l0, l1, l2⟩ := good_tl U
  have s0 : 0 ≤ (t : ℝ) ^ 2 * (2 * St U') := mul_nonneg (sq_nonneg _) St0
  have R := Real.sq_sqrt s0
  have G : Good U' √((t : ℝ) ^ 2 * (2 * St U')) := by
    rw [← e] at l0 l1 l2
    exact ⟨by exact_mod_cast hnt, Real.sqrt_nonneg _, R.ge, l0, l1, l2⟩
  obtain ⟨s, h, d⟩ := gauge_good G (by
    rw [Real.sqrt_le_left (by norm_num), e]; linarith)
  rw [R, e] at d
  obtain ⟨g, hg⟩ := back s h
  have d' : Ds s (ga g U) ≤ 1 / 400 := by rw [hg]; linarith
  obtain ⟨h', a, b, c⟩ := trans_gauge s U g d'
  exact ⟨s, h', a.trans d', b, c⟩

end P4.Tor
