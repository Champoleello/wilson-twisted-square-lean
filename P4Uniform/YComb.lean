import P4Uniform.TMain
import P4Uniform.YTrans

/-!
# The comb gauge with local bounds

The distance of the comb gauge from the reference is bounded by sums of the curvature over lines and planes, not by its total.
-/

open Quaternion Finset

namespace P4.Tor
variable {n t : ℕ} [NeZero n] [NeZero t]

/-- Sums of the curvature over lines and planes. -/
noncomputable def L1 (V : Fin 3 → Tx n t → SU2) (b : ZMod n) (c : ZMod t) : ℝ := ∑ a : ZMod n, ‖Fd V 0 1 (a, b, c)‖
noncomputable def L2 (V : Fin 3 → Tx n t → SU2) (b : ZMod n) (c : ZMod t) : ℝ := ∑ a : ZMod n, ‖Fd V 0 2 (a, b, c)‖
noncomputable def L3 (V : Fin 3 → Tx n t → SU2) (c : ZMod t) : ℝ := ∑ b : ZMod n, ‖Fd V 1 2 (0, b, c)‖
noncomputable def Lp (V : Fin 3 → Tx n t → SU2) (c : ZMod t) : ℝ := ∑ b : ZMod n, L1 V b c
/-- Sum of the three planes through the origin. -/
noncomputable def K0 (V : Fin 3 → Tx n t → SU2) : ℝ := Lp V 0 + ∑ c : ZMod t, L2 V 0 c + ∑ c : ZMod t, L3 V c

theorem L1_nonneg (V : Fin 3 → Tx n t → SU2) (b : ZMod n) (c : ZMod t) : 0 ≤ L1 V b c := sum_nonneg fun _ _ => norm_nonneg _
theorem L2_nonneg (V : Fin 3 → Tx n t → SU2) (b : ZMod n) (c : ZMod t) : 0 ≤ L2 V b c := sum_nonneg fun _ _ => norm_nonneg _
theorem L3_nonneg (V : Fin 3 → Tx n t → SU2) (c : ZMod t) : 0 ≤ L3 V c := sum_nonneg fun _ _ => norm_nonneg _
theorem Lp_nonneg (V : Fin 3 → Tx n t → SU2) (c : ZMod t) : 0 ≤ Lp V c := sum_nonneg fun _ _ => L1_nonneg _ _ _
theorem K0_nonneg (V : Fin 3 → Tx n t → SU2) : 0 ≤ K0 V :=
  add_nonneg (add_nonneg (Lp_nonneg _ _) (sum_nonneg fun _ _ => L2_nonneg _ _ _)) (sum_nonneg fun _ _ => L3_nonneg _ _)

theorem range_le {m k : ℕ} [NeZero m] (hk : k ≤ m) (F : ZMod m → ℝ) (h : ∀ x, 0 ≤ F x) : ∑ j ∈ range k, F (j : ZMod m) ≤ ∑ x, F x := by
  rw [← sum_range_zmod]
  exact sum_le_sum_of_subset_of_nonneg (fun j hj => by rw [mem_range] at *; omega) fun _ _ _ => h _

section
variable {V : Fin 3 → Tx n t → SU2} {M l L : ℝ} (D : Dat V M l L)
include D

theorem v1 {a b c : ℕ} (ha : a < n) (hb : b < n) (hc : c < t) : ‖tww V 1 a b c - tww V 1 0 b c‖ ≤ L1 V b c :=
  (w1_a D ha hb hc).trans (range_le ha.le (fun a => ‖Fd V 0 1 (a, (b : ZMod n), (c : ZMod t))‖) fun _ => norm_nonneg _)

theorem v2 {a b c : ℕ} (ha : a < n) (hb : b < n) (hc : c < t) : ‖tww V 2 a b c - tww V 2 0 b c‖ ≤ L2 V b c :=
  (w2_a D ha hb hc).trans (range_le ha.le (fun a => ‖Fd V 0 2 (a, (b : ZMod n), (c : ZMod t))‖) fun _ => norm_nonneg _)

theorem v3 {b c : ℕ} (hb : b < n) (hc : c < t) : ‖tww V 2 0 b c - tww V 2 0 0 c‖ ≤ L3 V c := by
  have := range_le hb.le (fun b => ‖Fd V 1 2 ((0 : ZMod n), b, (c : ZMod t))‖) fun _ => norm_nonneg _
  refine (w2_b D hb hc).trans (le_trans (le_of_eq ?_) this)
  exact sum_congr rfl fun j _ => by unfold sg' si; rw [Nat.cast_zero]

/-- First holonomy along the second axis. -/
theorem v4 {N b c : ℕ} (hN : N + 1 = n) (hb : b < n) (hc : c < t) : ‖tww V 0 N b c - tww V 0 N 0 c‖ ≤ Lp V c := by
  refine le_trans (teleQ (f := fun b => tww V 0 N b c) (r := fun b => L1 V (b : ZMod n) (c : ZMod t)) fun j hj => ?_)
    (range_le hb.le (fun b => L1 V b c) fun _ => L1_nonneg _ _ _)
  have s := s01 V c (show N < n by omega) (show j < n by omega) (Or.inr (by omega))
  rw [hN, ww_n0, D.comb.c1 (by omega) hc] at s
  have w := w1_a D (show N < n by omega) (show j < n by omega) hc
  rw [D.comb.c1 (by omega) hc] at w
  have e : L1 V (j : ZMod n) (c : ZMod t) = ∑ a ∈ range n, sg' V 0 1 a j c := (sum_range_zmod fun a => ‖Fd V 0 1 (a, (j : ZMod n), (c : ZMod t))‖).symm
  rw [e, show range n = range (N + 1) by rw [hN], sum_range_succ, s]
  linarith [swap_near (x := tww V 0 N j c) (z := tww V 1 N j c) (ww_norm V 0 N (j + 1) c)]

/-- First holonomy along the third axis. -/
theorem v5 {N c : ℕ} (hN : N + 1 = n) (hc : c < t) : ‖tww V 0 N 0 c - tww V 0 N 0 0‖ ≤ ∑ c, L2 V 0 c := by
  refine le_trans (teleQ (f := fun c => tww V 0 N 0 c) (r := fun c => L2 V 0 (c : ZMod t)) fun j hj => ?_)
    (range_le hc.le (fun c => L2 V 0 c) fun _ => L2_nonneg _ _ _)
  have s := s02 V N 0 j
  rw [hN, ww_n0, D.comb.c2 (by omega) (by omega)] at s
  have w := w2_a D (show N < n by omega) (show 0 < n by omega) (show j < t by omega)
  rw [D.comb.c2 (by omega) (by omega)] at w
  have e : L2 V 0 (j : ZMod t) = ∑ a ∈ range n, sg' V 0 2 a 0 j := by
    unfold sg' si; rw [Nat.cast_zero]; exact (sum_range_zmod fun a => ‖Fd V 0 2 (a, 0, (j : ZMod t))‖).symm
  rw [e, show range n = range (N + 1) by rw [hN], sum_range_succ, s]
  linarith [swap_near (x := tww V 0 N 0 j) (z := tww V 2 N 0 j) (ww_norm V 0 N 0 (j + 1))]

/-- Second holonomy along the third axis. -/
theorem v6 {N c : ℕ} (hN : N + 1 = n) (hc : c < t) : ‖tww V 1 0 N c - tww V 1 0 N 0‖ ≤ ∑ c, L3 V c := by
  refine le_trans (teleQ (f := fun c => tww V 1 0 N c) (r := fun c => L3 V (c : ZMod t)) fun j hj => ?_)
    (range_le hc.le (fun c => L3 V c) fun _ => L3_nonneg _ _)
  have s := s12 V 0 N j
  rw [hN, ww_n1, D.comb.c2 (by omega) (by omega)] at s
  have w := w2_b D (show N < n by omega) (show j < t by omega)
  rw [D.comb.c2 (by omega) (by omega)] at w
  have e : L3 V (j : ZMod t) = ∑ b ∈ range n, sg' V 1 2 0 b j := by
    unfold sg' si; rw [Nat.cast_zero]; exact (sum_range_zmod fun b => ‖Fd V 1 2 (0, b, (j : ZMod t))‖).symm
  rw [e, show range n = range (N + 1) by rw [hN], sum_range_succ, s]
  linarith [swap_near (x := tww V 1 0 N j) (z := tww V 2 0 N j) (ww_norm V 1 0 N (j + 1))]

omit D in
theorem one_L1 (a b c : ℕ) : sg' V 0 1 a b c ≤ L1 V (b : ZMod n) (c : ZMod t) :=
  single_le_sum (f := fun a : ZMod n => ‖Fd V 0 1 (a, (b : ZMod n), (c : ZMod t))‖) (fun _ _ => norm_nonneg _) (mem_univ _)
omit D in
theorem one_L2 (a b c : ℕ) : sg' V 0 2 a b c ≤ L2 V (b : ZMod n) (c : ZMod t) :=
  single_le_sum (f := fun a : ZMod n => ‖Fd V 0 2 (a, (b : ZMod n), (c : ZMod t))‖) (fun _ _ => norm_nonneg _) (mem_univ _)
omit D in
theorem one_L3 (b c : ℕ) : sg' V 1 2 0 b c ≤ L3 V (c : ZMod t) := by
  unfold sg' si; rw [Nat.cast_zero]
  exact single_le_sum (f := fun b : ZMod n => ‖Fd V 1 2 (0, b, (c : ZMod t))‖) (fun _ _ => norm_nonneg _) (mem_univ _)
omit D in
theorem L1_Lp (b : ZMod n) (c : ZMod t) : L1 V b c ≤ Lp V c := single_le_sum (f := fun b => L1 V b c) (fun _ _ => L1_nonneg _ _ _) (mem_univ b)
omit D in
theorem parts : Lp V 0 ≤ K0 V ∧ ∑ c, L2 V 0 c ≤ K0 V ∧ ∑ c, L3 V c ≤ K0 V := by
  have a := Lp_nonneg V 0
  have b : 0 ≤ ∑ c, L2 V 0 c := sum_nonneg fun _ _ => L2_nonneg _ _ _
  have c : 0 ≤ ∑ c, L3 V c := sum_nonneg fun _ _ => L3_nonneg _ _
  unfold K0; exact ⟨by linarith, by linarith, by linarith⟩

/-- The three holonomies nearly satisfy the relations of the twist. -/
theorem holo' {N T : ℕ} (hN : N + 1 = n) (hT : T + 1 = t) :
    ‖tww V 0 N 0 0 * tww V 1 0 N 0 + tww V 1 0 N 0 * tww V 0 N 0 0‖ ≤ 3 * K0 V ∧
    ‖tww V 0 N 0 0 * tww V 2 0 0 T - tww V 2 0 0 T * tww V 0 N 0 0‖ ≤ 3 * K0 V ∧
    ‖tww V 1 0 N 0 * tww V 2 0 0 T - tww V 2 0 0 T * tww V 1 0 N 0‖ ≤ 3 * K0 V := by
  obtain ⟨k1, k2, k3⟩ := parts (V := V)
  refine ⟨?_, ?_, ?_⟩
  · have s := s01' V 0 hN hN
    have o := (one_L1 (V := V) N N 0).trans (L1_Lp _ _)
    rw [s, hN, ww_n0, ww_n1, Nat.cast_zero] at o
    have a := v4 D hN (show N < n by omega) (show 0 < t by omega)
    have b := (v1 D (show N < n by omega) (show N < n by omega) (show 0 < t by omega)).trans (L1_Lp _ _)
    rw [Nat.cast_zero] at a b
    have r := rel_near (p := tww V 0 N 0 0) (p' := tww V 0 N N 0) (q := tww V 1 0 N 0) (q' := tww V 1 N N 0) 1 abs_one (ww_norm _ _ _ _ _) (ww_norm _ _ _ _ _)
    rw [Quaternion.coe_one, one_mul, one_mul] at r
    linarith
  · have s := s02 V N 0 T
    have L : ∀ c, L2 V 0 c ≤ ∑ c, L2 V 0 c := fun c => single_le_sum (f := fun c => L2 V 0 c) (fun _ _ => L2_nonneg _ _ _) (mem_univ c)
    have o := one_L2 (V := V) N 0 T
    rw [s, hN, hT, ww_n0, ww_n2, Nat.cast_zero] at o
    have a := v5 D hN (show T < t by omega)
    have b := v2 D (show N < n by omega) (show 0 < n by omega) (show T < t by omega)
    rw [Nat.cast_zero] at b
    have r := rel_near (p := tww V 0 N 0 0) (p' := tww V 0 N 0 T) (q := tww V 2 0 0 T) (q' := tww V 2 N 0 T) (-1) (by simp) (ww_norm _ _ _ _ _) (ww_norm _ _ _ _ _)
    simp only [Quaternion.coe_neg, Quaternion.coe_one, neg_mul, one_mul, ← sub_eq_add_neg] at r
    linarith [L (T : ZMod t)]
  · have s := s12 V 0 N T
    have L : ∀ c, L3 V c ≤ ∑ c, L3 V c := fun c => single_le_sum (f := fun c => L3 V c) (fun _ _ => L3_nonneg _ _) (mem_univ c)
    have o := one_L3 (V := V) N T
    rw [s, hN, hT, ww_n1, ww_n2] at o
    have a := v6 D hN (show T < t by omega)
    have b := v3 D (show N < n by omega) (show T < t by omega)
    have r := rel_near (p := tww V 1 0 N 0) (p' := tww V 1 0 N T) (q := tww V 2 0 0 T) (q' := tww V 2 0 N T) (-1) (by simp) (ww_norm _ _ _ _ _) (ww_norm _ _ _ _ _)
    simp only [Quaternion.coe_neg, Quaternion.coe_one, neg_mul, one_mul, ← sub_eq_add_neg] at r
    linarith [L (T : ZMod t)]

end

theorem L1_ga (h : Tx n t → SU2) (V : Fin 3 → Tx n t → SU2) (b : ZMod n) (c : ZMod t) : L1 (ga h V) b c = L1 V b c := by unfold L1; simp only [Fd_ga]
theorem L2_ga (h : Tx n t → SU2) (V : Fin 3 → Tx n t → SU2) (b : ZMod n) (c : ZMod t) : L2 (ga h V) b c = L2 V b c := by unfold L2; simp only [Fd_ga]
theorem L3_ga (h : Tx n t → SU2) (V : Fin 3 → Tx n t → SU2) (c : ZMod t) : L3 (ga h V) c = L3 V c := by unfold L3; simp only [Fd_ga]
theorem Lp_ga (h : Tx n t → SU2) (V : Fin 3 → Tx n t → SU2) (c : ZMod t) : Lp (ga h V) c = Lp V c := by unfold Lp; simp only [L1_ga]
theorem K0_ga (h : Tx n t → SU2) (V : Fin 3 → Tx n t → SU2) : K0 (ga h V) = K0 V := by unfold K0; simp only [Lp_ga, L2_ga, L3_ga]

set_option maxHeartbeats 1600000 in
/-- **The comb gauge with local bounds.** -/
theorem comb_local (U : Fin 3 → Tx n t → SU2) : ∃ (s : TSg) (h : Tx n t → SU2),
    (∀ x, bd s (ga h U) 0 x ≤ if x.1.val + 1 = n then 28 * (K0 U + Lp U x.2.2) else 0) ∧
    (∀ x, bd s (ga h U) 1 x ≤ (if x.2.1.val + 1 = n then 28 * K0 U else 0) + L1 U x.2.1 x.2.2) ∧
    (∀ x, bd s (ga h U) 2 x ≤ (if x.2.2.val + 1 = t then 28 * K0 U else 0) + L2 U x.2.1 x.2.2 + L3 U x.2.2) := by
  obtain ⟨N, hN⟩ : ∃ N, N + 1 = n := ⟨n - 1, by have := NeZero.ne n; omega⟩
  obtain ⟨T, hT⟩ : ∃ T, T + 1 = t := ⟨t - 1, by have := NeZero.ne t; omega⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = max (n : ℝ) t := ⟨_, rfl⟩
  have hn : (n : ℝ) ≤ L := hL ▸ le_max_left _ _
  have ht : (t : ℝ) ≤ L := hL ▸ le_max_right _ _
  have L1' : 1 ≤ L := le_trans (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)) hn
  obtain ⟨V, hV⟩ : ∃ V, V = ga (tkk U) U := ⟨_, rfl⟩
  have S0 : 0 ≤ St U := by unfold St; positivity
  have sV : St V = St U := by rw [hV, St_ga]
  have n1 : 0 ≤ ∑ x, ‖Fd V 0 1 x‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have n2 : 0 ≤ ∑ x, ‖Fd V 0 2 x‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have n3 : 0 ≤ ∑ x, ‖Fd V 1 2 x‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have M2 : √(2 * St U) ^ 2 = 2 * St U := Real.sq_sqrt (by linarith)
  have ex : 2 * St U = ∑ x, ‖Fd V 0 1 x‖ ^ 2 + ∑ x, ‖Fd V 0 2 x‖ ^ 2 + ∑ x, ‖Fd V 1 2 x‖ ^ 2 := by rw [← sV]; unfold St; ring
  have D : Dat V (√(2 * St U)) (√L) L :=
    { comb := hV ▸ comb_kk U
      M0 := Real.sqrt_nonneg _
      l1 := Real.one_le_sqrt.2 L1'
      hl := Real.sq_sqrt (by linarith)
      hn := hn
      ht := ht
      h01 := by rw [M2, ex]; linarith
      h02 := by rw [M2, ex]; linarith
      h12 := by rw [M2, ex]; linarith }
  have eK : K0 U = K0 V := by rw [hV, K0_ga]
  have e1 : ∀ b c, L1 U b c = L1 V b c := fun b c => by rw [hV, L1_ga]
  have e2 : ∀ b c, L2 U b c = L2 V b c := fun b c => by rw [hV, L2_ga]
  have e3 : ∀ c, L3 U c = L3 V c := fun c => by rw [hV, L3_ga]
  have ep : ∀ c, Lp U c = Lp V c := fun c => by rw [hV, Lp_ga]
  have k0 := K0_nonneg V
  obtain ⟨k1, k2, k3⟩ := parts (V := V)
  obtain ⟨h1, h2, h3⟩ := holo' D hN hT
  obtain ⟨g, hg, gp, gq⟩ := rot_pair (ww_norm V 0 N 0 0) (ww_norm V 1 0 N 0)
  have gp' : ‖qi * g - g * tww V 0 N 0 0‖ ≤ 12 * K0 V := by linarith
  have gq' : ‖qj * g - g * tww V 1 0 N 0‖ ≤ 12 * K0 V := by linarith
  have si' : star qi = -qi := by ext <;> simp [qi]
  have sj' : star qj = -qj := by ext <;> simp [qj]
  have ci := rot_comm nqi hg (ww_norm V 2 0 0 T) gp' h2 si' (ustar_mul (ww_norm _ _ _ _ _)) (ww_norm _ _ _ _ _)
  have cj := rot_comm nqj hg (ww_norm V 2 0 0 T) gq' h3 sj' (ustar_mul (ww_norm _ _ _ _ _)) (ww_norm _ _ _ _ _)
  obtain ⟨s, hs, rs⟩ := near_sign (r := g * tww V 2 0 0 T * star g) (δ := 27 * K0 V)
    (by rw [norm_mul, norm_mul, norm_star, hg, ww_norm]; norm_num) (by linarith) (by linarith)
  obtain ⟨G, hG⟩ : ∃ G : SU2, (G : ℍ[ℝ]) = g := ⟨⟨g, by rw [mem_sphere_zero_iff_norm]; exact hg⟩, rfl⟩
  refine ⟨⟨s, hs⟩, (fun _ => G) * tkk U, ?_⟩
  rw [← ga_ga, ← hV, eK]
  simp only [e1, e2, e3, ep]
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
  have co : ∀ x : Tx n t, si x.1.val x.2.1.val x.2.2.val = x := fun x => by simp only [si, ZMod.natCast_zmod_val, Prod.mk.eta]
  have vl0 : ∀ x : Tx n t, x.1.val < n := fun x => ZMod.val_lt _
  have vl1 : ∀ x : Tx n t, x.2.1.val < n := fun x => ZMod.val_lt _
  have vl2 : ∀ x : Tx n t, x.2.2.val < t := fun x => ZMod.val_lt _
  have eV : ∀ i (x : Tx n t), (V i x : ℍ[ℝ]) = tww V i x.1.val x.2.1.val x.2.2.val := fun i x => by unfold tww; rw [co]
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
  · unfold bd; rw [uv, eV]
    by_cases q : x.1.val + 1 = n
    · have A : Ar s 0 x = qi := by simp [Ar, q]
      have hx : x.1.val = N := by omega
      rw [A, wr _ _ nqi, if_pos q, hx]
      have a := v4 D hN (vl1 x) (vl2 x)
      have b := v5 D hN (vl2 x)
      rw [ZMod.natCast_zmod_val] at a
      have e : g * tww V 0 N x.2.1.val x.2.2.val - qi * g = -(qi * g - g * tww V 0 N 0 0)
          + g * (tww V 0 N x.2.1.val x.2.2.val - tww V 0 N 0 x.2.2.val) + g * (tww V 0 N 0 x.2.2.val - tww V 0 N 0 0) := by noncomm_ring
      rw [e]; refine norm_add₃_le.trans ?_
      rw [norm_neg, norm_mul, norm_mul, hg]; linarith [Lp_nonneg V x.2.2]
    · have A : Ar s 0 x = 1 := by simp [Ar, q]
      rw [A, bulk, D.comb.c0 (by have := vl0 x; omega) (vl1 x) (vl2 x), if_neg q, sub_self, norm_zero]
  · unfold bd; rw [uv, eV]
    have w := v1 D (vl0 x) (vl1 x) (vl2 x)
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at w
    by_cases q : x.2.1.val + 1 = n
    · have A : Ar s 1 x = qj := by simp [Ar, q]
      have hx : x.2.1.val = N := by omega
      rw [hx] at w
      rw [A, wr _ _ nqj, if_pos q, hx]
      have b := v6 D hN (vl2 x)
      have e : g * tww V 1 x.1.val N x.2.2.val - qj * g = -(qj * g - g * tww V 1 0 N 0)
          + g * (tww V 1 x.1.val N x.2.2.val - tww V 1 0 N x.2.2.val) + g * (tww V 1 0 N x.2.2.val - tww V 1 0 N 0) := by noncomm_ring
      rw [e]; refine norm_add₃_le.trans ?_
      rw [norm_neg, norm_mul, norm_mul, hg]; linarith
    · have A : Ar s 1 x = 1 := by simp [Ar, q]
      rw [D.comb.c1 (by have := vl1 x; omega) (vl2 x)] at w
      rw [A, bulk, if_neg q, zero_add]; exact w
  · unfold bd; rw [uv, eV]
    have w1 := v2 D (vl0 x) (vl1 x) (vl2 x)
    have w2 := v3 D (vl1 x) (vl2 x)
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at w1
    rw [ZMod.natCast_zmod_val] at w2
    have w : ‖tww V 2 x.1.val x.2.1.val x.2.2.val - tww V 2 0 0 x.2.2.val‖ ≤ L2 V x.2.1 x.2.2 + L3 V x.2.2 := by
      rw [← sub_add_sub_cancel _ (tww V 2 0 x.2.1.val x.2.2.val)]
      exact (norm_add_le _ _).trans (add_le_add w1 w2)
    by_cases q : x.2.2.val + 1 = t
    · have A : Ar s 2 x = s := by simp [Ar, q]
      have hx : x.2.2.val = T := by omega
      have sn : ‖(s : ℍ[ℝ])‖ = 1 := by rw [Quaternion.norm_coe]; rcases hs with h | h <;> rw [h] <;> simp
      rw [hx] at w
      rw [A, wr _ _ sn, if_pos q, hx]
      have e : g * tww V 2 x.1.val x.2.1.val T - s * g = (g * tww V 2 0 0 T * star g - s) * g
          + g * (tww V 2 x.1.val x.2.1.val T - tww V 2 0 0 T) := by
        have g1 := ustar_mul hg
        calc _ = g * tww V 2 0 0 T * 1 - s * g + g * (tww V 2 x.1.val x.2.1.val T - tww V 2 0 0 T) := by noncomm_ring
          _ = _ := by rw [← g1]; noncomm_ring
      rw [e]; refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, hg]; linarith
    · have A : Ar s 2 x = 1 := by simp [Ar, q]
      rw [D.comb.c2 (by have := vl2 x; omega) (by omega)] at w
      rw [A, bulk, if_neg q, zero_add]; exact w

end P4.Tor
