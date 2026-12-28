import P4Uniform.YComb
import Mathlib.Algebra.Order.Chebyshev

/-!
# Sums over lines of the curvature

The size `nm f` of a function on the torus is its Euclidean norm. A sum over a line of length `n` multiplies it by at most `n`.
-/

open Quaternion Finset

namespace P4.Tor
variable {n t : ℕ} [NeZero n] [NeZero t]

/-- Euclidean norm of a function on the torus. -/
noncomputable def nm (f : Tx n t → ℝ) : ℝ := √(∑ x, f x ^ 2)

theorem nm_nonneg (f : Tx n t → ℝ) : 0 ≤ nm f := Real.sqrt_nonneg _
theorem nm_sq (f : Tx n t → ℝ) : nm f ^ 2 = ∑ x, f x ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem nm_add (f g : Tx n t → ℝ) : nm (fun x => f x + g x) ≤ nm f + nm g := by
  have h : ∀ f : Tx n t → ℝ, nm f = ‖(WithLp.toLp 2 f : EuclideanSpace ℝ (Tx n t))‖ := fun f => by
    rw [EuclideanSpace.norm_eq]; unfold nm; simp
  rw [h, h, h]
  exact norm_add_le (WithLp.toLp 2 f : EuclideanSpace ℝ (Tx n t)) (WithLp.toLp 2 g)

theorem nm_mul {r : ℝ} (hr : 0 ≤ r) (f : Tx n t → ℝ) : nm (fun x => r * f x) = r * nm f := by
  unfold nm; simp only [mul_pow]; rw [← mul_sum, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]

theorem nm_mono {f g : Tx n t → ℝ} (h0 : ∀ x, 0 ≤ f x) (h : ∀ x, f x ≤ g x) : nm f ≤ nm g :=
  Real.sqrt_le_sqrt (sum_le_sum fun x _ => pow_le_pow_left₀ (h0 x) (h x) 2)

theorem nm_le {f : Tx n t → ℝ} {r : ℝ} (hr : 0 ≤ r) (h : ∑ x, f x ^ 2 ≤ r ^ 2) : nm f ≤ r := by
  unfold nm; exact (Real.sqrt_le_sqrt h).trans (Real.sqrt_sq hr).le

/-- Sum over the first coordinate. -/
def Q0 (f : Tx n t → ℝ) (x : Tx n t) : ℝ := ∑ u : ZMod n, f (u, x.2)
/-- Sum over the second coordinate. -/
def Q1 (f : Tx n t → ℝ) (x : Tx n t) : ℝ := ∑ v : ZMod n, f (x.1, v, x.2.2)

theorem Q0_nonneg {f : Tx n t → ℝ} (h : ∀ x, 0 ≤ f x) (x : Tx n t) : 0 ≤ Q0 f x := sum_nonneg fun _ _ => h _
theorem Q1_nonneg {f : Tx n t → ℝ} (h : ∀ x, 0 ≤ f x) (x : Tx n t) : 0 ≤ Q1 f x := sum_nonneg fun _ _ => h _

theorem line_sq {m : ℕ} [NeZero m] (g : ZMod m → ℝ) : (∑ u, g u) ^ 2 ≤ m * ∑ u, g u ^ 2 := by
  have := sq_sum_le_card_mul_sum_sq (s := univ) (f := g)
  rwa [card_univ, ZMod.card] at this

theorem nm_Q0 (f : Tx n t → ℝ) : nm (Q0 f) ≤ n * nm f := by
  refine nm_le (mul_nonneg (Nat.cast_nonneg _) (nm_nonneg _)) ?_
  rw [mul_pow, nm_sq]
  refine (sum_le_sum fun x _ => line_sq fun u => f (u, x.2)).trans (le_of_eq ?_)
  simp only [Fintype.sum_prod_type, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  have e := sum_tx fun x => f x ^ 2
  simp only [Fintype.sum_prod_type] at e
  rw [show ∑ x, ∑ x_1, ∑ x_2, f (x, x_1, x_2) ^ 2 = ∑ b, ∑ c, ∑ a, f (a, b, c) ^ 2 from by
    rw [sum_comm]; exact sum_congr rfl fun b _ => sum_comm]
  simp only [← mul_sum]; ring

theorem nm_Q1 (f : Tx n t → ℝ) : nm (Q1 f) ≤ n * nm f := by
  refine nm_le (mul_nonneg (Nat.cast_nonneg _) (nm_nonneg _)) ?_
  rw [mul_pow, nm_sq]
  refine (sum_le_sum fun x _ => line_sq fun v => f (x.1, v, x.2.2)).trans (le_of_eq ?_)
  simp only [Fintype.sum_prod_type, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  rw [show ∑ x, ∑ x_1, ∑ x_2, f (x, x_1, x_2) ^ 2 = ∑ a, ∑ c, ∑ b, f (a, b, c) ^ 2 from sum_congr rfl fun b _ => sum_comm]
  simp only [← mul_sum]; ring

/-- Projecting on a layer along the first axis costs at most a factor `n`. -/
theorem layer0 (a0 : ZMod n) {f : Tx n t → ℝ} (h : ∀ x, 0 ≤ f x) : ∑ x : Tx n t, f (a0, x.2) ≤ n * ∑ x, f x := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun a => ∑ y : ZMod n × ZMod t, f (a, y)) (fun _ _ => sum_nonneg fun _ _ => h _) (mem_univ a0)) (Nat.cast_nonneg _)

theorem layer1 (b0 : ZMod n) {f : Tx n t → ℝ} (h : ∀ x, 0 ≤ f x) : ∑ x : Tx n t, f (x.1, b0, x.2.2) ≤ n * ∑ x, f x := by
  simp only [Fintype.sum_prod_type, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  rw [mul_sum]
  exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
    (single_le_sum (f := fun b => ∑ c, f (a, b, c)) (fun _ _ => sum_nonneg fun _ _ => h _) (mem_univ b0)) (Nat.cast_nonneg _)

/-- Square root of the curvature density. -/
noncomputable def dd (U : Fin 3 → Tx n t → SU2) (x : Tx n t) : ℝ := √(cd U x)

theorem dd_nonneg (U : Fin 3 → Tx n t → SU2) (x : Tx n t) : 0 ≤ dd U x := Real.sqrt_nonneg _
theorem dd_sq (U : Fin 3 → Tx n t → SU2) (x : Tx n t) : dd U x ^ 2 = cd U x := Real.sq_sqrt (cd_nonneg _ _)

theorem dd_01 (U : Fin 3 → Tx n t → SU2) (x : Tx n t) : ‖Fd U 0 1 x‖ ≤ dd U x :=
  Real.le_sqrt_of_sq_le (by unfold cd; nlinarith [sq_nonneg ‖Fd U 0 2 x‖, sq_nonneg ‖Fd U 1 2 x‖])
theorem dd_02 (U : Fin 3 → Tx n t → SU2) (x : Tx n t) : ‖Fd U 0 2 x‖ ≤ dd U x :=
  Real.le_sqrt_of_sq_le (by unfold cd; nlinarith [sq_nonneg ‖Fd U 0 1 x‖, sq_nonneg ‖Fd U 1 2 x‖])
theorem dd_12 (U : Fin 3 → Tx n t → SU2) (x : Tx n t) : ‖Fd U 1 2 x‖ ≤ dd U x :=
  Real.le_sqrt_of_sq_le (by unfold cd; nlinarith [sq_nonneg ‖Fd U 0 1 x‖, sq_nonneg ‖Fd U 0 2 x‖])

/-- The curvature is antisymmetric. -/
theorem Fd_symm (U : Fin 3 → Tx n t → SU2) (i j : Fin 3) (x : Tx n t) : ‖Fd U j i x‖ = ‖Fd U i j x‖ := by
  have e : eta j i x = eta i j x := by
    unfold eta; exact if_congr (by tauto) rfl rfl
  have : Fd U j i x = -((eta i j x : ℍ[ℝ]) * Fd U i j x) := by
    unfold Fd; rw [e]
    have a : (eta i j x : ℍ[ℝ]) * eta i j x = 1 := by
      rw [← Quaternion.coe_mul]; rcases eta_sq i j x with h | h <;> rw [h] <;> norm_num
    rw [mul_sub, ← mul_assoc (eta i j x : ℍ[ℝ]) (eta i j x : ℍ[ℝ]), a, one_mul, neg_sub]
  rw [this, norm_neg, norm_mul, Quaternion.norm_coe]
  rcases eta_sq i j x with h | h <;> rw [h] <;> simp

theorem dd_10 (U : Fin 3 → Tx n t → SU2) (x : Tx n t) : ‖Fd U 1 0 x‖ ≤ dd U x := (Fd_symm U 0 1 x).le.trans (dd_01 U x)
theorem dd_20 (U : Fin 3 → Tx n t → SU2) (x : Tx n t) : ‖Fd U 2 0 x‖ ≤ dd U x := (Fd_symm U 0 2 x).le.trans (dd_02 U x)
theorem dd_21 (U : Fin 3 → Tx n t → SU2) (x : Tx n t) : ‖Fd U 2 1 x‖ ≤ dd U x := (Fd_symm U 1 2 x).le.trans (dd_12 U x)

/-- Configurations whose layers next to the seams are not worse than average, with `r = t * M`. -/
structure Good (U : Fin 3 → Tx n t → SU2) (r : ℝ) : Prop where
  nt : (n : ℝ) ≤ t
  r0 : 0 ≤ r
  tot : t ^ 2 * (2 * St U) ≤ r ^ 2
  s0 : ly p0N p00 U ≤ 2 * (2 * St U)
  s1 : ly p1N p10 U ≤ 2 * (2 * St U)
  s2 : ly p2N p20 U ≤ 2 * (2 * St U)

section
variable {U : Fin 3 → Tx n t → SU2} {r : ℝ} (G : Good U r)
include G

omit G in
theorem one_n : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)

omit G in
theorem St0 : 0 ≤ 2 * St U := by unfold St; positivity

/-- `n * nm f ≤ 2 r` for the projected curvature. -/
theorem sm_of {f : Tx n t → ℝ} (h : ∑ x, f x ^ 2 ≤ 2 * (2 * St U)) : n * nm f ≤ 2 * r := by
  have a := St0 (U := U)
  have n0 := one_n (n := n)
  have n2 : (n : ℝ) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by linarith) G.nt 2
  have b := mul_le_mul_of_nonneg_right n2 a
  refine abs_le_of_sq_le_sq' ?_ (by linarith [G.r0]) |>.2
  rw [mul_pow, nm_sq]
  nlinarith [G.tot, mul_le_mul_of_nonneg_left h (sq_nonneg (n : ℝ))]

/-- For double projections, `nm f ≤ 2 r`. -/
theorem db_of {f : Tx n t → ℝ} (h : ∑ x, f x ^ 2 ≤ n * (2 * (2 * St U))) : nm f ≤ 2 * r := by
  have a := St0 (U := U)
  have n0 := one_n (n := n)
  have n2 : (n : ℝ) ≤ t ^ 2 := by nlinarith [G.nt]
  have b := mul_le_mul_of_nonneg_right n2 a
  refine nm_le (by linarith [G.r0]) ?_
  nlinarith [G.tot, sq_nonneg r]

omit G in
theorem sq1 (p : Tx n t → Tx n t) (h : ∑ x, cd U (p x) ≤ 2 * (2 * St U)) : ∑ x, (dd U (p x)) ^ 2 ≤ 2 * (2 * St U) := by simpa only [dd_sq] using h

theorem lay : (∑ x, cd U (p0N x) ≤ 2 * (2 * St U) ∧ ∑ x, cd U (p00 x) ≤ 2 * (2 * St U)) ∧
    (∑ x, cd U (p1N x) ≤ 2 * (2 * St U) ∧ ∑ x, cd U (p10 x) ≤ 2 * (2 * St U)) ∧
    (∑ x, cd U (p2N x) ≤ 2 * (2 * St U) ∧ ∑ x, cd U (p20 x) ≤ 2 * (2 * St U)) := by
  have p : ∀ p : Tx n t → Tx n t, 0 ≤ ∑ x, cd U (p x) := fun p => sum_nonneg fun _ _ => cd_nonneg _ _
  have a := G.s0; have b := G.s1; have c := G.s2
  unfold ly at a b c; rw [sum_add_distrib] at a b c
  exact ⟨⟨by linarith [p p00], by linarith [p p0N]⟩, ⟨by linarith [p p10], by linarith [p p1N]⟩, ⟨by linarith [p p20], by linarith [p p2N]⟩⟩

theorem lay_id : ∑ x, cd U x ≤ 2 * (2 * St U) := by rw [cd_tot]; linarith [St0 (U := U)]

/-- The constant `K0` in terms of the layers: `t * K0² ≤ 18 r²`... in the form used later. -/
theorem K0_le : K0 U ≤ 5 * r ∧ nm (fun _ : Tx n t => K0 U) ≤ n * (5 * r) := by
  obtain ⟨⟨-, a0⟩, ⟨-, a1⟩, ⟨-, a2⟩⟩ := lay G
  have e := St0 (U := U)
  have n0 := one_n (n := n)
  have t0 := one_n (n := t)
  obtain ⟨E, hE⟩ : ∃ E, E = 2 * St U := ⟨_, rfl⟩
  have tot := G.tot
  rw [← hE] at a0 a1 a2 e tot
  -- the three planes
  have f0 : n * ∑ y : ZMod n × ZMod t, cd U (0, y) ≤ 2 * E := by
    refine le_trans (le_of_eq ?_) a0
    unfold p00; simp only [Fintype.sum_prod_type, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  have f1 : n * ∑ a : ZMod n, ∑ c : ZMod t, cd U (a, 0, c) ≤ 2 * E := by
    refine le_trans (le_of_eq ?_) a1
    unfold p10; simp only [Fintype.sum_prod_type, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_sum]
  have f2 : t * ∑ a : ZMod n, ∑ b : ZMod n, cd U (a, b, 0) ≤ 2 * E := by
    refine le_trans (le_of_eq ?_) a2
    unfold p20; simp only [Fintype.sum_prod_type, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_sum]
  have g0 : (∑ c, L3 U c) ^ 2 ≤ 2 * t * E := by
    have a : ∑ c, L3 U c ≤ ∑ c : ZMod t, ∑ b : ZMod n, dd U (0, b, c) := sum_le_sum fun c _ => sum_le_sum fun b _ => dd_12 U _
    have b : 0 ≤ ∑ c, L3 U c := sum_nonneg fun _ _ => L3_nonneg _ _
    refine (pow_le_pow_left₀ b a 2).trans ((line_sq _).trans ?_)
    have : ∑ c : ZMod t, (∑ b : ZMod n, dd U (0, b, c)) ^ 2 ≤ n * ∑ y : ZMod n × ZMod t, cd U (0, y) := by
      refine (sum_le_sum fun c _ => line_sq fun b => dd U (0, b, c)).trans (le_of_eq ?_)
      simp only [dd_sq]; rw [← mul_sum, Fintype.sum_prod_type, sum_comm]
    nlinarith [mul_le_mul_of_nonneg_left (this.trans f0) (by linarith : (0:ℝ) ≤ t)]
  have g1 : (∑ c, L2 U 0 c) ^ 2 ≤ 2 * t * E := by
    have a : ∑ c, L2 U 0 c ≤ ∑ c : ZMod t, ∑ a : ZMod n, dd U (a, 0, c) := sum_le_sum fun c _ => sum_le_sum fun b _ => dd_02 U _
    have b : 0 ≤ ∑ c, L2 U 0 c := sum_nonneg fun _ _ => L2_nonneg _ _ _
    refine (pow_le_pow_left₀ b a 2).trans ((line_sq _).trans ?_)
    have : ∑ c : ZMod t, (∑ a : ZMod n, dd U (a, 0, c)) ^ 2 ≤ n * ∑ a : ZMod n, ∑ c : ZMod t, cd U (a, 0, c) := by
      refine (sum_le_sum fun c _ => line_sq fun a => dd U (a, 0, c)).trans (le_of_eq ?_)
      simp only [dd_sq]; rw [← mul_sum, sum_comm]
    nlinarith [mul_le_mul_of_nonneg_left (this.trans f1) (by linarith : (0:ℝ) ≤ t)]
  have g2 : (Lp U 0) ^ 2 ≤ 2 * t * E := by
    have a : Lp U 0 ≤ ∑ b : ZMod n, ∑ a : ZMod n, dd U (a, b, 0) := sum_le_sum fun c _ => sum_le_sum fun b _ => dd_01 U _
    refine (pow_le_pow_left₀ (Lp_nonneg _ _) a 2).trans ((line_sq _).trans ?_)
    have : ∑ b : ZMod n, (∑ a : ZMod n, dd U (a, b, 0)) ^ 2 ≤ n * ∑ a : ZMod n, ∑ b : ZMod n, cd U (a, b, 0) := by
      refine (sum_le_sum fun c _ => line_sq fun a => dd U (a, c, 0)).trans (le_of_eq ?_)
      simp only [dd_sq]; rw [← mul_sum, sum_comm]
    have p : 0 ≤ ∑ a : ZMod n, ∑ b : ZMod n, cd U (a, b, 0) := sum_nonneg fun _ _ => sum_nonneg fun _ _ => cd_nonneg _ _
    have q : (n : ℝ) * n ≤ t * t := mul_le_mul G.nt G.nt (by linarith) (by linarith)
    have h1 := mul_le_mul_of_nonneg_left this (by linarith : (0:ℝ) ≤ n)
    have h2 := mul_le_mul_of_nonneg_right q p
    have h3 := mul_le_mul_of_nonneg_left f2 (by linarith : (0:ℝ) ≤ t)
    linarith
  have K : (K0 U) ^ 2 ≤ 18 * t * E := by
    unfold K0
    nlinarith [sq_nonneg (Lp U 0 - ∑ c, L2 U 0 c), sq_nonneg (Lp U 0 - ∑ c, L3 U c), sq_nonneg (∑ c, L2 U 0 c - ∑ c, L3 U c)]
  have K1 : t * (K0 U) ^ 2 ≤ 18 * r ^ 2 := by
    have := mul_le_mul_of_nonneg_left K (by linarith : (0:ℝ) ≤ t)
    nlinarith
  constructor
  · refine abs_le_of_sq_le_sq' ?_ (by linarith [G.r0]) |>.2
    nlinarith [mul_le_mul_of_nonneg_right t0 (sq_nonneg (K0 U)), sq_nonneg r]
  · refine nm_le (mul_nonneg (by linarith) (by linarith [G.r0])) ?_
    simp only [sum_const, card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul, Nat.cast_mul]
    have := mul_le_mul_of_nonneg_left K1 (sq_nonneg (n : ℝ))
    have p := mul_nonneg (sq_nonneg (n : ℝ)) (sq_nonneg r)
    calc _ = (n : ℝ) ^ 2 * (t * K0 U ^ 2) := by ring
      _ ≤ _ := this
      _ ≤ _ := by linarith

/-- Pointwise bound on the sum over a plane. -/
theorem plane_le (c : ZMod t) : ∑ b : ZMod n, ∑ a : ZMod n, dd U (a, b, c) ≤ r := by
  refine abs_le_of_sq_le_sq' ?_ G.r0 |>.2
  refine (line_sq _).trans ?_
  have : ∑ b : ZMod n, (∑ a : ZMod n, dd U (a, b, c)) ^ 2 ≤ n * (2 * St U) := by
    refine (sum_le_sum fun b _ => line_sq fun a => dd U (a, b, c)).trans ?_
    simp only [dd_sq]; rw [← mul_sum, sum_comm, ← cd_tot]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    simp only [Fintype.sum_prod_type]
    exact sum_le_sum fun a _ => sum_le_sum fun b _ => single_le_sum (f := fun c => cd U (a, b, c)) (fun _ _ => cd_nonneg _ _) (mem_univ c)
  have q : (n : ℝ) * n ≤ t * t := mul_le_mul G.nt G.nt (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h1 := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) n)
  have h2 := mul_le_mul_of_nonneg_right q (St0 (U := U))
  linarith [G.tot]

end

end P4.Tor
