import P4Uniform.TTree

/-!
# Small action on the twisted torus gives a transverse gauge

If `L⁴ S ≤ c`, with `L` a bound for the sides, some periodic gauge brings the configuration close to one of the two
flat references. There it is transverse and all its covariant differences are bounded by `8 S`.
-/

open Quaternion Finset

namespace P4
variable {n t : ℕ} [NeZero n] [NeZero t]

theorem holo {V : Fin 3 → Tx n t → SU} {M l L : ℝ} (D : Dat V M l L) {N T : ℕ} (hN : N + 1 = n) (hT : T + 1 = t) :
    ‖tww V 0 N 0 0 * tww V 1 0 N 0 + tww V 1 0 N 0 * tww V 0 N 0 0‖ ≤ 3 * (L * M) ∧
    ‖tww V 0 N 0 0 * tww V 2 0 0 T - tww V 2 0 0 T * tww V 0 N 0 0‖ ≤ 3 * (L * M) ∧
    ‖tww V 1 0 N 0 * tww V 2 0 0 T - tww V 2 0 0 T * tww V 1 0 N 0‖ ≤ 3 * (L * M) := by
  have lm := lM D
  have L1 : M ≤ L * M := by nlinarith [D.l1, D.hl, D.M0]
  refine ⟨?_, ?_, ?_⟩
  · have s := s01' V 0 hN hN
    have o := one_sg V 0 1 N N 0 D.M0 D.h01
    rw [s, hN, ww_n0, ww_n1] at o
    have a := w0_b D hN (show N < n by omega) (show 0 < t by omega)
    have b := (w1_a D (show N < n by omega) (show N < n by omega) (show 0 < t by omega)).trans (lineA D D.h01 (by omega) N 0)
    have r := rel_near (p := tww V 0 N 0 0) (p' := tww V 0 N N 0) (q := tww V 1 0 N 0) (q' := tww V 1 N N 0) 1 abs_one (ww_norm _ _ _ _ _) (ww_norm _ _ _ _ _)
    rw [Quaternion.coe_one, one_mul, one_mul] at r
    linarith
  · have s := s02 V N 0 T
    have o := one_sg V 0 2 N 0 T D.M0 D.h02
    rw [s, hN, hT, ww_n0, ww_n2] at o
    have a := w0_c D hN (show T < t by omega)
    have b := (w2_a D (show N < n by omega) (show 0 < n by omega) (show T < t by omega)).trans (lineA D D.h02 (by omega) 0 T)
    have r := rel_near (p := tww V 0 N 0 0) (p' := tww V 0 N 0 T) (q := tww V 2 0 0 T) (q' := tww V 2 N 0 T) (-1) (by simp) (ww_norm _ _ _ _ _) (ww_norm _ _ _ _ _)
    simp only [Quaternion.coe_neg, Quaternion.coe_one, neg_mul, one_mul, ← sub_eq_add_neg] at r
    linarith
  · have s := s12 V 0 N T
    have o := one_sg V 1 2 0 N T D.M0 D.h12
    rw [s, hN, hT, ww_n1, ww_n2] at o
    have a := w1_c D hN (show T < t by omega)
    have b := (w2_b D (show N < n by omega) (show T < t by omega)).trans (lineB D D.h12 (by omega) 0 T)
    have r := rel_near (p := tww V 1 0 N 0) (p' := tww V 1 0 N T) (q := tww V 2 0 0 T) (q' := tww V 2 0 N T) (-1) (by simp) (ww_norm _ _ _ _ _) (ww_norm _ _ _ _ _)
    simp only [Quaternion.coe_neg, Quaternion.coe_one, neg_mul, one_mul, ← sub_eq_add_neg] at r
    linarith

/-- Commutation passes to the rotated third holonomy. -/
theorem rot_comm {a g p r : ℍ[ℝ]} {δ ε : ℝ} (ha : ‖a‖ = 1) (hg : ‖g‖ = 1) (hr : ‖r‖ = 1) (h : ‖a * g - g * p‖ ≤ δ)
    (hc : ‖p * r - r * p‖ ≤ ε) (has : star a = -a) (hps : star p * p = 1) (hp : ‖p‖ = 1) :
    ‖a * (g * r * star g) - g * r * star g * a‖ ≤ 2 * δ + ε := by
  have h2 : ‖p * star g - star g * a‖ ≤ δ := by
    have e : p * star g - star g * a = -(star g * (a * g - g * p) * star g) := by
      have g1 := ustar_mul hg
      have g2 := umul_star hg
      calc _ = (star g * g) * p * star g - star g * a * (g * star g) := by rw [g1, g2]; noncomm_ring
        _ = _ := by noncomm_ring
    rw [e, norm_neg, norm_mul, norm_mul, norm_star, hg, one_mul, mul_one]; exact h
  have e : a * (g * r * star g) - g * r * star g * a
      = (a * g - g * p) * (r * star g) + g * (p * r - r * p) * star g + (g * r) * (p * star g - star g * a) := by noncomm_ring
  rw [e]
  refine (norm_add₃_le).trans ?_
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_star, hg, hr]
  linarith

theorem sq_of_le {x y : ℝ} (h0 : 0 ≤ x) (h : x ≤ y) : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ h0 h 2

theorem card_last0 {m : ℕ} [NeZero m] : ∑ a : ZMod m, (if a.val + 1 = m then (1 : ℝ) else 0) ≤ 1 := by
  rw [← sum_range_zmod]
  obtain ⟨N, hN⟩ : ∃ N, m = N + 1 := ⟨m - 1, by have := NeZero.ne m; omega⟩
  rw [sum_eq_single N]
  · split_ifs <;> norm_num
  · intro b hb hne
    rw [mem_range] at hb
    rw [ZMod.val_cast_of_lt hb, if_neg (by omega)]
  · intro h; rw [mem_range] at h; omega

theorem last_nonneg {m : ℕ} [NeZero m] : 0 ≤ ∑ a : ZMod m, (if a.val + 1 = m then (1 : ℝ) else 0) :=
  sum_nonneg fun _ _ => by split_ifs <;> norm_num

theorem tthree_le {A B C L : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (a : A ≤ L) (b : B ≤ L) (c : C ≤ 1) : A * B * C ≤ L ^ 2 := by
  calc _ ≤ (L * L) * 1 := mul_le_mul (mul_le_mul a b hB (hA.trans a)) c hC (mul_nonneg (hA.trans a) (hA.trans a))
    _ = _ := by ring

/-- Number of sites on the last layer in each direction. -/
theorem seam0 {L : ℝ} (cN : (Fintype.card (ZMod n) : ℝ) ≤ L) (cT : (Fintype.card (ZMod t) : ℝ) ≤ L) :
    ∑ x : Tx n t, (if x.1.val + 1 = n then (1 : ℝ) else 0) ≤ L ^ 2 := by
  have s0 : ∀ c : ZMod n → ℝ, ∑ x : Tx n t, c x.1 = (Fintype.card (ZMod n) * Fintype.card (ZMod t)) * ∑ a, c a := fun c => by
    rw [Fintype.sum_prod_type]
    simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, Fintype.card_prod, Nat.cast_mul]
  exact (s0 fun a => if a.val + 1 = n then 1 else 0).le.trans
    (tthree_le (Nat.cast_nonneg _) (Nat.cast_nonneg _) last_nonneg cN cT card_last0)

theorem seam1 {L : ℝ} (cN : (Fintype.card (ZMod n) : ℝ) ≤ L) (cT : (Fintype.card (ZMod t) : ℝ) ≤ L) :
    ∑ x : Tx n t, (if x.2.1.val + 1 = n then (1 : ℝ) else 0) ≤ L ^ 2 := by
  have s0 : ∀ c : ZMod n → ℝ, ∑ x : Tx n t, c x.2.1 = (Fintype.card (ZMod n) * Fintype.card (ZMod t)) * ∑ a, c a := fun c => by
    simp only [Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]; ring
  exact (s0 fun a => if a.val + 1 = n then 1 else 0).le.trans
    (tthree_le (Nat.cast_nonneg _) (Nat.cast_nonneg _) last_nonneg cN cT card_last0)

theorem seam2 {L : ℝ} (cN : (Fintype.card (ZMod n) : ℝ) ≤ L) :
    ∑ x : Tx n t, (if x.2.2.val + 1 = t then (1 : ℝ) else 0) ≤ L ^ 2 := by
  have s0 : ∀ c : ZMod t → ℝ, ∑ x : Tx n t, c x.2.2 = (Fintype.card (ZMod n) * Fintype.card (ZMod n)) * ∑ a, c a := fun c => by
    simp only [Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul]; ring
  exact (s0 fun a => if a.val + 1 = t then 1 else 0).le.trans
    (tthree_le (Nat.cast_nonneg _) (Nat.cast_nonneg _) last_nonneg cN cN card_last0)

set_option maxHeartbeats 1600000 in
/-- A gauge near the reference, from the action alone. -/
theorem first_gauge (U : Fin 3 → Tx n t → SU) {L : ℝ} (hn : (n : ℝ) ≤ L) (ht : (t : ℝ) ≤ L) :
    ∃ (s : TSg) (h : Tx n t → SU), Ds s (ga h U) ≤ 5070 * L ^ 4 * St U := by
  obtain ⟨N, hN⟩ : ∃ N, N + 1 = n := ⟨n - 1, by have := NeZero.ne n; omega⟩
  obtain ⟨T, hT⟩ : ∃ T, T + 1 = t := ⟨t - 1, by have := NeZero.ne t; omega⟩
  have L1 : 1 ≤ L := le_trans (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)) hn
  obtain ⟨V, hV⟩ : ∃ V, V = ga (tkk U) U := ⟨_, rfl⟩
  have S0 : 0 ≤ St U := by unfold St; positivity
  have sV : St V = St U := by rw [hV, St_ga]
  have n1 : 0 ≤ ∑ x, ‖Fd V 0 1 x‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have n2 : 0 ≤ ∑ x, ‖Fd V 0 2 x‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have n3 : 0 ≤ ∑ x, ‖Fd V 1 2 x‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨M, hM⟩ : ∃ M, M = √(2 * St U) := ⟨_, rfl⟩
  have M2 : M ^ 2 = 2 * St U := by rw [hM, Real.sq_sqrt (by linarith)]
  have ex : 2 * St U = ∑ x, ‖Fd V 0 1 x‖ ^ 2 + ∑ x, ‖Fd V 0 2 x‖ ^ 2 + ∑ x, ‖Fd V 1 2 x‖ ^ 2 := by rw [← sV]; unfold St; ring
  have D : Dat V M (√L) L :=
    { comb := hV ▸ comb_kk U
      M0 := hM ▸ Real.sqrt_nonneg _
      l1 := Real.one_le_sqrt.2 L1
      hl := Real.sq_sqrt (by linarith)
      hn := hn
      ht := ht
      h01 := by rw [M2, ex]; linarith
      h02 := by rw [M2, ex]; linarith
      h12 := by rw [M2, ex]; linarith }
  have lm := lM D
  have lm0 : 0 ≤ √L * M := mul_nonneg (Real.sqrt_nonneg _) D.M0
  obtain ⟨h1, h2, h3⟩ := holo D hN hT
  obtain ⟨g, hg, gp, gq⟩ := rot_pair (ww_norm V 0 N 0 0) (ww_norm V 1 0 N 0)
  have gp' : ‖qi * g - g * tww V 0 N 0 0‖ ≤ 12 * (L * M) := by linarith
  have gq' : ‖qj * g - g * tww V 1 0 N 0‖ ≤ 12 * (L * M) := by linarith
  have si' : star qi = -qi := by ext <;> simp [qi]
  have sj' : star qj = -qj := by ext <;> simp [qj]
  have ci := rot_comm nqi hg (ww_norm V 2 0 0 T) gp' h2 si' (ustar_mul (ww_norm _ _ _ _ _)) (ww_norm _ _ _ _ _)
  have cj := rot_comm nqj hg (ww_norm V 2 0 0 T) gq' h3 sj' (ustar_mul (ww_norm _ _ _ _ _)) (ww_norm _ _ _ _ _)
  obtain ⟨s, hs, rs⟩ := near_sign (r := g * tww V 2 0 0 T * star g) (δ := 27 * (L * M))
    (by rw [norm_mul, norm_mul, norm_star, hg, ww_norm]; norm_num) (by linarith) (by linarith)
  obtain ⟨G, hG⟩ : ∃ G : SU, (G : ℍ[ℝ]) = g := ⟨⟨g, by rw [mem_sphere_zero_iff_norm]; exact hg⟩, rfl⟩
  refine ⟨⟨s, hs⟩, (fun _ => G) * tkk U, ?_⟩
  rw [← ga_ga, ← hV]
  have uv : ∀ i x, ul ⟨s, hs⟩ (ga (fun _ => G) V) i x = g * V i x * star g * star (Ar s i x) := fun i x => by rw [ul_ga, hG]
  have bulk : ∀ (w : ℍ[ℝ]), ‖g * w * star g * star 1 - 1‖ = ‖w - 1‖ := fun w => by
    rw [star_one, mul_one, ← conj_norm hg (w - 1), mul_sub, sub_mul, mul_one, umul_star hg]
  have wr : ∀ (w a : ℍ[ℝ]), ‖a‖ = 1 → ‖g * w * star g * star a - 1‖ = ‖g * w - a * g‖ := fun w a ha => by
    have : g * w * star g * star a - 1 = (g * w - a * g) * (star g * star a) := by
      have a1 := umul_star ha
      have g1 := umul_star hg
      calc _ = g * w * star g * star a - a * star a := by rw [a1]
        _ = g * w * star g * star a - a * (g * star g) * star a := by rw [g1, mul_one]
        _ = _ := by noncomm_ring
    rw [this, norm_mul, norm_mul, norm_star, norm_star, hg, ha, one_mul, mul_one]
  have tL0' := tL0 D
  have LM : 0 ≤ L * M := mul_nonneg tL0' D.M0
  have co : ∀ x : Tx n t, si x.1.val x.2.1.val x.2.2.val = x := fun x => by
    simp only [si, ZMod.natCast_zmod_val, Prod.mk.eta]
  have vl0 : ∀ x : Tx n t, x.1.val < n := fun x => ZMod.val_lt _
  have vl1 : ∀ x : Tx n t, x.2.1.val < n := fun x => ZMod.val_lt _
  have vl2 : ∀ x : Tx n t, x.2.2.val < t := fun x => ZMod.val_lt _
  have eV : ∀ i (x : Tx n t), (V i x : ℍ[ℝ]) = tww V i x.1.val x.2.1.val x.2.2.val := fun i x => by unfold tww; rw [co]
  have small : (2 * (√L * M)) ^ 2 = 4 * (L * M ^ 2) := by rw [mul_pow, mul_pow, D.hl]; ring
  -- pointwise bounds
  have P0 : ∀ x : Tx n t, ‖ul ⟨s, hs⟩ (ga (fun _ => G) V) 0 x - 1‖ ^ 2
      ≤ 4 * (L * M ^ 2) + (if x.1.val + 1 = n then 1 else 0) * (841 * (L * M) ^ 2) := fun x => by
    rw [uv, eV]
    by_cases q : x.1.val + 1 = n
    · have A : Ar s 0 x = qi := by simp [Ar, q]
      have hx : x.1.val = N := by omega
      rw [A, wr _ _ nqi, if_pos q, hx, one_mul]
      have a := (w0_b D hN (vl1 x) (vl2 x)).trans' le_rfl
      have b := w0_c D hN (vl2 x)
      have e : g * tww V 0 N x.2.1.val x.2.2.val - qi * g = -(qi * g - g * tww V 0 N 0 0)
          + g * (tww V 0 N x.2.1.val x.2.2.val - tww V 0 N 0 x.2.2.val) + g * (tww V 0 N 0 x.2.2.val - tww V 0 N 0 0) := by noncomm_ring
      have z : ‖g * tww V 0 N x.2.1.val x.2.2.val - qi * g‖ ≤ 29 * (L * M) := by
        rw [e]; refine norm_add₃_le.trans ?_
        rw [norm_neg, norm_mul, norm_mul, hg]; linarith
      have := sq_of_le (norm_nonneg _) z
      nlinarith [mul_nonneg tL0' (sq_nonneg M)]
    · have A : Ar s 0 x = 1 := by simp [Ar, q]
      rw [A, bulk, D.comb.c0 (by have := vl0 x; omega) (vl1 x) (vl2 x), if_neg q, sub_self, norm_zero]
      nlinarith [mul_nonneg tL0' (sq_nonneg M)]
  have P1 : ∀ x : Tx n t, ‖ul ⟨s, hs⟩ (ga (fun _ => G) V) 1 x - 1‖ ^ 2
      ≤ 4 * (L * M ^ 2) + (if x.2.1.val + 1 = n then 1 else 0) * (841 * (L * M) ^ 2) := fun x => by
    rw [uv, eV]
    have w := (w1_a D (vl0 x) (vl1 x) (vl2 x)).trans (lineA D D.h01 (vl0 x).le _ _)
    by_cases q : x.2.1.val + 1 = n
    · have A : Ar s 1 x = qj := by simp [Ar, q]
      have hx : x.2.1.val = N := by omega
      rw [hx] at w
      rw [A, wr _ _ nqj, if_pos q, hx, one_mul]
      have b := w1_c D hN (vl2 x)
      have e : g * tww V 1 x.1.val N x.2.2.val - qj * g = -(qj * g - g * tww V 1 0 N 0)
          + g * (tww V 1 x.1.val N x.2.2.val - tww V 1 0 N x.2.2.val) + g * (tww V 1 0 N x.2.2.val - tww V 1 0 N 0) := by noncomm_ring
      have z : ‖g * tww V 1 x.1.val N x.2.2.val - qj * g‖ ≤ 29 * (L * M) := by
        rw [e]; refine norm_add₃_le.trans ?_
        rw [norm_neg, norm_mul, norm_mul, hg]; linarith
      have := sq_of_le (norm_nonneg _) z
      nlinarith [mul_nonneg tL0' (sq_nonneg M)]
    · have A : Ar s 1 x = 1 := by simp [Ar, q]
      rw [D.comb.c1 (by have := vl1 x; omega) (vl2 x)] at w
      rw [A, bulk, if_neg q, zero_mul, add_zero, ← small]
      exact sq_of_le (norm_nonneg _) (by linarith)
  have P2 : ∀ x : Tx n t, ‖ul ⟨s, hs⟩ (ga (fun _ => G) V) 2 x - 1‖ ^ 2
      ≤ 4 * (L * M ^ 2) + (if x.2.2.val + 1 = t then 1 else 0) * (841 * (L * M) ^ 2) := fun x => by
    rw [uv, eV]
    have w := w2_all D (vl0 x) (vl1 x) (vl2 x)
    by_cases q : x.2.2.val + 1 = t
    · have A : Ar s 2 x = s := by simp [Ar, q]
      have hx : x.2.2.val = T := by omega
      have sn : ‖(s : ℍ[ℝ])‖ = 1 := by rw [Quaternion.norm_coe]; rcases hs with h | h <;> rw [h] <;> simp
      rw [hx] at w
      rw [A, wr _ _ sn, if_pos q, hx, one_mul]
      have e : g * tww V 2 x.1.val x.2.1.val T - s * g = (g * tww V 2 0 0 T * star g - s) * g
          + g * (tww V 2 x.1.val x.2.1.val T - tww V 2 0 0 T) := by
        have g1 := ustar_mul hg
        calc _ = g * tww V 2 0 0 T * 1 - s * g + g * (tww V 2 x.1.val x.2.1.val T - tww V 2 0 0 T) := by noncomm_ring
          _ = _ := by rw [← g1]; noncomm_ring
      have z : ‖g * tww V 2 x.1.val x.2.1.val T - s * g‖ ≤ 29 * (L * M) := by
        rw [e]; refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, hg]; linarith
      have := sq_of_le (norm_nonneg _) z
      nlinarith [mul_nonneg tL0' (sq_nonneg M)]
    · have A : Ar s 2 x = 1 := by simp [Ar, q]
      rw [D.comb.c2 (by have := vl2 x; omega) (by omega)] at w
      rw [A, bulk, if_neg q, zero_mul, add_zero, ← small]
      exact sq_of_le (norm_nonneg _) w
  -- summation
  have cN : (Fintype.card (ZMod n) : ℝ) ≤ L := by rw [ZMod.card]; exact hn
  have cT : (Fintype.card (ZMod t) : ℝ) ≤ L := by rw [ZMod.card]; exact ht
  have cN0 : (0 : ℝ) ≤ Fintype.card (ZMod n) := Nat.cast_nonneg _
  have cT0 : (0 : ℝ) ≤ Fintype.card (ZMod t) := Nat.cast_nonneg _
  have cX : (Fintype.card (Tx n t) : ℝ) ≤ L ^ 3 := by
    rw [Fintype.card_prod, Fintype.card_prod]; push_cast
    calc _ ≤ L * (L * L) := mul_le_mul cN (mul_le_mul cN cT cT0 tL0') (mul_nonneg cN0 cT0) tL0'
      _ = _ := by ring
  have q0 := seam0 (n := n) (t := t) cN cT
  have q1 := seam1 (n := n) (t := t) cN cT
  have q2 := seam2 (n := n) (t := t) cN
  have tot : ∀ (i : Fin 3) (χ : Tx n t → ℝ), ∑ x, χ x ≤ L ^ 2 →
      (∀ x, ‖ul ⟨s, hs⟩ (ga (fun _ => G) V) i x - 1‖ ^ 2 ≤ 4 * (L * M ^ 2) + χ x * (841 * (L * M) ^ 2)) →
      ∑ x, ‖ul ⟨s, hs⟩ (ga (fun _ => G) V) i x - 1‖ ^ 2 ≤ 845 * (L ^ 4 * M ^ 2) := fun i χ hχ hp => by
    refine (sum_le_sum fun x _ => hp x).trans ?_
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_mul]
    have a := mul_le_mul_of_nonneg_right cX (show 0 ≤ 4 * (L * M ^ 2) by positivity)
    have b := mul_le_mul_of_nonneg_right hχ (show 0 ≤ 841 * (L * M) ^ 2 by positivity)
    calc _ ≤ L ^ 3 * (4 * (L * M ^ 2)) + L ^ 2 * (841 * (L * M) ^ 2) := add_le_add a b
      _ = _ := by ring
  unfold Ds
  rw [Fin.sum_univ_three]
  have t0 := tot 0 _ q0 P0
  have t1 := tot 1 _ q1 P1
  have t2 := tot 2 _ q2 P2
  have : 5070 * L ^ 4 * St U = 2535 * (L ^ 4 * M ^ 2) := by rw [M2]; ring
  rw [this]; linarith

/-- **Transverse gauge on the twisted torus.** `St` is the Wilson action with one unit of twist, without the factor
`β`; `Ts` are the shifts covariant for the flat reference with holonomies `i, j, s`. -/
theorem torus_gauge (U : Fin 3 → Tx n t → SU) {L : ℝ} (hn : (n : ℝ) ≤ L) (ht : (t : ℝ) ≤ L) (hS : L ^ 4 * St U ≤ 1 / 2028000) :
    ∃ (s : TSg) (h : Tx n t → SU),
      Ds s (ga h U) ≤ 5070 * L ^ 4 * St U ∧
      ∑ i, ((Ts s i).symm (vl s (ga h U) i) - vl s (ga h U) i) = 0 ∧
      ∑ i, ∑ j, ‖Ts s i (vl s (ga h U) j) - vl s (ga h U) j‖ ^ 2 ≤ 8 * St U := by
  obtain ⟨s, h0, d⟩ := first_gauge U hn ht
  obtain ⟨h, a, b, c⟩ := trans_gauge s U h0 (d.trans (by linarith))
  exact ⟨s, h, a.trans d, b, c⟩

end P4
