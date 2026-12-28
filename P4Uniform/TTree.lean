import P4Uniform.TStat
import Mathlib.Algebra.Order.Chebyshev

/-!
# A first gauge from the action alone

The comb gauge on the torus, with strips, brings every configuration to the twisted reference with error
`‖u - 1‖₂² ≤ 5070 L⁴ S`, where `L` bounds the sides.
-/

open Quaternion Finset

namespace P4
variable {n t : ℕ}

/-- Sites from natural coordinates. -/
def si (a b c : ℕ) : Tx n t := ((a : ZMod n), (b : ZMod n), (c : ZMod t))

theorem si0 (a b c : ℕ) : (si a b c : Tx n t) + es 0 = si (a + 1) b c := by simp [si, es]
theorem si1 (a b c : ℕ) : (si a b c : Tx n t) + es 1 = si a (b + 1) c := by simp [si, es]
theorem si2 (a b c : ℕ) : (si a b c : Tx n t) + es 2 = si a b (c + 1) := by simp [si, es]

theorem si_n0 (b c : ℕ) : (si n b c : Tx n t) = si 0 b c := by simp [si]
theorem si_n1 (a c : ℕ) : (si a n c : Tx n t) = si a 0 c := by simp [si]
theorem si_n2 (a b : ℕ) : (si a b t : Tx n t) = si a b 0 := by simp [si]

/-- Comb along the third axis, then the second, then the first. -/
noncomputable def k3 (U : Fin 3 → Tx n t → SU) : ℕ → SU
  | 0 => 1
  | c + 1 => k3 U c * U 2 (si 0 0 c)
noncomputable def k2 (U : Fin 3 → Tx n t → SU) (c : ℕ) : ℕ → SU
  | 0 => k3 U c
  | b + 1 => k2 U c b * U 1 (si 0 b c)
noncomputable def tk1 (U : Fin 3 → Tx n t → SU) (b c : ℕ) : ℕ → SU
  | 0 => k2 U c b
  | a + 1 => tk1 U b c a * U 0 (si a b c)
noncomputable def tkk (U : Fin 3 → Tx n t → SU) (x : Tx n t) : SU := tk1 U x.2.1.val x.2.2.val x.1.val

theorem kk_si (U : Fin 3 → Tx n t → SU) {a b c : ℕ} (ha : a < n) (hb : b < n) (hc : c < t) : tkk U (si a b c) = tk1 U b c a := by
  unfold tkk si; rw [ZMod.val_cast_of_lt ha, ZMod.val_cast_of_lt hb, ZMod.val_cast_of_lt hc]

/-- Values in natural coordinates. -/
noncomputable def tww (V : Fin 3 → Tx n t → SU) (i : Fin 3) (a b c : ℕ) : ℍ[ℝ] := V i (si a b c)

theorem ww_norm (V : Fin 3 → Tx n t → SU) (i : Fin 3) (a b c : ℕ) : ‖tww V i a b c‖ = 1 := su_norm _

/-- The comb gauge is one on the comb. -/
structure Comb (V : Fin 3 → Tx n t → SU) : Prop where
  c0 : ∀ {a b c}, a + 1 < n → b < n → c < t → tww V 0 a b c = 1
  c1 : ∀ {b c}, b + 1 < n → c < t → tww V 1 0 b c = 1
  c2 : ∀ {c}, c + 1 < t → 0 < n → tww V 2 0 0 c = 1

theorem comb_kk (U : Fin 3 → Tx n t → SU) : Comb (ga (tkk U) U) where
  c0 {a b c} ha hb hc := by
    unfold tww ga
    rw [si0, kk_si U (by omega) hb hc, kk_si U ha hb hc]
    simp [tk1]
  c1 {b c} hb hc := by
    unfold tww ga
    rw [si1, kk_si U (by omega) (by omega) hc, kk_si U (by omega) hb hc]
    simp [tk1, k2]
  c2 {c} hc hn := by
    unfold tww ga
    rw [si2, kk_si U hn hn (by omega), kk_si U hn hn hc]
    simp [tk1, k2, k3]

/-- Defects in natural coordinates. -/
noncomputable def sg' (V : Fin 3 → Tx n t → SU) (i j : Fin 3) (a b c : ℕ) : ℝ := ‖Fd V i j (si a b c)‖

theorem sg'_nonneg (V : Fin 3 → Tx n t → SU) (i j : Fin 3) (a b c : ℕ) : 0 ≤ sg' V i j a b c := norm_nonneg _

theorem s01 (V : Fin 3 → Tx n t → SU) {a b : ℕ} (c : ℕ) (ha : a < n) (hb : b < n) (h : a + 1 < n ∨ b + 1 < n) :
    sg' V 0 1 a b c = ‖tww V 0 a b c * tww V 1 (a + 1) b c - tww V 1 a b c * tww V 0 a (b + 1) c‖ := by
  have e : eta 0 1 (si a b c : Tx n t) = 1 := by
    simp only [eta, tw, si, ZMod.val_cast_of_lt ha, ZMod.val_cast_of_lt hb]
    rw [if_pos (by simp), if_neg (by omega)]
  unfold sg' Fd tww
  rw [e, si0, si1, Quaternion.coe_one, one_mul]

theorem s01' (V : Fin 3 → Tx n t → SU) {a b : ℕ} (c : ℕ) (ha : a + 1 = n) (hb : b + 1 = n) :
    sg' V 0 1 a b c = ‖tww V 0 a b c * tww V 1 (a + 1) b c + tww V 1 a b c * tww V 0 a (b + 1) c‖ := by
  have e : eta 0 1 (si a b c : Tx n t) = -1 := by
    simp only [eta, tw, si, ZMod.val_cast_of_lt (show a < n by omega), ZMod.val_cast_of_lt (show b < n by omega)]
    rw [if_pos (by simp), if_pos ⟨ha, hb⟩]
  unfold sg' Fd tww
  rw [e, si0, si1]; congr 1; push_cast; noncomm_ring

theorem s02 (V : Fin 3 → Tx n t → SU) (a b c : ℕ) :
    sg' V 0 2 a b c = ‖tww V 0 a b c * tww V 2 (a + 1) b c - tww V 2 a b c * tww V 0 a b (c + 1)‖ := by
  have e : eta 0 2 (si a b c : Tx n t) = 1 := by simp [eta]
  unfold sg' Fd tww
  rw [e, si0, si2, Quaternion.coe_one, one_mul]

theorem s12 (V : Fin 3 → Tx n t → SU) (a b c : ℕ) :
    sg' V 1 2 a b c = ‖tww V 1 a b c * tww V 2 a (b + 1) c - tww V 2 a b c * tww V 1 a b (c + 1)‖ := by
  have e : eta 1 2 (si a b c : Tx n t) = 1 := by simp [eta]
  unfold sg' Fd tww
  rw [e, si1, si2, Quaternion.coe_one, one_mul]

theorem ww_n0 (V : Fin 3 → Tx n t → SU) (i : Fin 3) (b c : ℕ) : tww V i n b c = tww V i 0 b c := by unfold tww; rw [si_n0]
theorem ww_n1 (V : Fin 3 → Tx n t → SU) (i : Fin 3) (a c : ℕ) : tww V i a n c = tww V i a 0 c := by unfold tww; rw [si_n1]
theorem ww_n2 (V : Fin 3 → Tx n t → SU) (i : Fin 3) (a b : ℕ) : tww V i a b t = tww V i a b 0 := by unfold tww; rw [si_n2]

/-- Telescoping of quaternions. -/
theorem teleQ {f : ℕ → ℍ[ℝ]} {r : ℕ → ℝ} {k : ℕ} (h : ∀ j, j < k → ‖f (j + 1) - f j‖ ≤ r j) : ‖f k - f 0‖ ≤ ∑ j ∈ range k, r j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ← sub_add_sub_cancel (f (k + 1)) (f k) (f 0), add_comm (∑ j ∈ range k, r j)]
    exact (norm_add_le _ _).trans (add_le_add (h k (by omega)) (ih fun j hj => h j (by omega)))

variable [NeZero n] [NeZero t]

/-- Cauchy-Schwarz on a set of sites. -/
theorem cs_sites {ι : Type*} (s : Finset ι) (φ : ι → Tx n t) (inj : Set.InjOn φ s) (V : Fin 3 → Tx n t → SU) (i j : Fin 3)
    {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K) (hs : (s.card : ℝ) ≤ K ^ 2) (hV : ∑ x, ‖Fd V i j x‖ ^ 2 ≤ M ^ 2) :
    ∑ k ∈ s, ‖Fd V i j (φ k)‖ ≤ K * M := by
  have a := sq_sum_le_card_mul_sum_sq (s := s) (f := fun k => ‖Fd V i j (φ k)‖)
  have b : ∑ k ∈ s, ‖Fd V i j (φ k)‖ ^ 2 ≤ ∑ x, ‖Fd V i j x‖ ^ 2 := by
    classical
    rw [← sum_image (s := s) (g := φ) (f := fun x => ‖Fd V i j x‖ ^ 2) inj]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  refine abs_le_of_sq_le_sq' ?_ (mul_nonneg hK hM) |>.2
  calc _ ≤ (s.card : ℝ) * ∑ k ∈ s, ‖Fd V i j (φ k)‖ ^ 2 := a
    _ ≤ K ^ 2 * M ^ 2 := mul_le_mul hs (b.trans hV) (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
    _ = _ := by ring

omit [NeZero n] [NeZero t] in
theorem cast_inj {m a b : ℕ} (ha : a < m) (hb : b < m) (h : (a : ZMod m) = b) : a = b := by
  have := congrArg ZMod.val h
  rwa [ZMod.val_cast_of_lt ha, ZMod.val_cast_of_lt hb] at this

section est
variable (V : Fin 3 → Tx n t → SU) {M l L : ℝ}

/-- Data of the estimates: `l² = L`, the sides are at most `L`, the defects at most `M` in `ℓ²`. -/
structure Dat (V : Fin 3 → Tx n t → SU) (M l L : ℝ) : Prop where
  comb : Comb V
  M0 : 0 ≤ M
  l1 : 1 ≤ l
  hl : l ^ 2 = L
  hn : (n : ℝ) ≤ L
  ht : (t : ℝ) ≤ L
  h01 : ∑ x, ‖Fd V 0 1 x‖ ^ 2 ≤ M ^ 2
  h02 : ∑ x, ‖Fd V 0 2 x‖ ^ 2 ≤ M ^ 2
  h12 : ∑ x, ‖Fd V 1 2 x‖ ^ 2 ≤ M ^ 2

variable {V}

theorem lineA (D : Dat V M l L) {i j : Fin 3} (h : ∑ x, ‖Fd V i j x‖ ^ 2 ≤ M ^ 2) {k : ℕ} (hk : k ≤ n) (b c : ℕ) :
    ∑ a ∈ range k, sg' V i j a b c ≤ l * M := by
  refine cs_sites (range k) (fun a => si a b c) (fun a ha a' ha' e => ?_) V i j D.M0 (by linarith [D.l1]) ?_ h
  · rw [coe_range, Set.mem_Iio] at ha ha'
    exact cast_inj (by omega) (by omega) (congrArg Prod.fst e)
  · rw [card_range, D.hl]; exact le_trans (by exact_mod_cast hk) D.hn

theorem lineB (D : Dat V M l L) {i j : Fin 3} (h : ∑ x, ‖Fd V i j x‖ ^ 2 ≤ M ^ 2) {k : ℕ} (hk : k ≤ n) (a c : ℕ) :
    ∑ b ∈ range k, sg' V i j a b c ≤ l * M := by
  refine cs_sites (range k) (fun b => si a b c) (fun b hb b' hb' e => ?_) V i j D.M0 (by linarith [D.l1]) ?_ h
  · rw [coe_range, Set.mem_Iio] at hb hb'
    exact cast_inj (by omega) (by omega) (congrArg (fun x : Tx n t => x.2.1) e)
  · rw [card_range, D.hl]; exact le_trans (by exact_mod_cast hk) D.hn

theorem tL0 (D : Dat V M l L) : 0 ≤ L := by rw [← D.hl]; positivity

theorem planeAB (D : Dat V M l L) {i j : Fin 3} (h : ∑ x, ‖Fd V i j x‖ ^ 2 ≤ M ^ 2) {k : ℕ} (hk : k ≤ n) (c : ℕ) :
    ∑ b ∈ range k, ∑ a ∈ range n, sg' V i j a b c ≤ L * M := by
  rw [← sum_product']
  refine cs_sites (range k ×ˢ range n) (fun p => si p.2 p.1 c) (fun p hp p' hp' e => ?_) V i j D.M0 (tL0 D) ?_ h
  · rw [mem_coe, mem_product, mem_range, mem_range] at hp hp'
    exact Prod.ext (cast_inj (by omega) (by omega) (congrArg (fun x : Tx n t => x.2.1) e))
      (cast_inj hp.2 hp'.2 (congrArg Prod.fst e))
  · rw [card_product, card_range, card_range, sq]; push_cast
    exact mul_le_mul (le_trans (by exact_mod_cast hk) D.hn) D.hn (Nat.cast_nonneg _) (tL0 D)

theorem planeAC (D : Dat V M l L) {i j : Fin 3} (h : ∑ x, ‖Fd V i j x‖ ^ 2 ≤ M ^ 2) {k : ℕ} (hk : k ≤ t) (b : ℕ) :
    ∑ c ∈ range k, ∑ a ∈ range n, sg' V i j a b c ≤ L * M := by
  rw [← sum_product']
  refine cs_sites (range k ×ˢ range n) (fun p => si p.2 b p.1) (fun p hp p' hp' e => ?_) V i j D.M0 (tL0 D) ?_ h
  · rw [mem_coe, mem_product, mem_range, mem_range] at hp hp'
    exact Prod.ext (cast_inj (by omega) (by omega) (congrArg (fun x : Tx n t => x.2.2) e))
      (cast_inj hp.2 hp'.2 (congrArg Prod.fst e))
  · rw [card_product, card_range, card_range, sq]; push_cast
    exact mul_le_mul (le_trans (by exact_mod_cast hk) D.ht) D.hn (Nat.cast_nonneg _) (tL0 D)

theorem planeBC (D : Dat V M l L) {i j : Fin 3} (h : ∑ x, ‖Fd V i j x‖ ^ 2 ≤ M ^ 2) {k : ℕ} (hk : k ≤ t) (a : ℕ) :
    ∑ c ∈ range k, ∑ b ∈ range n, sg' V i j a b c ≤ L * M := by
  rw [← sum_product']
  refine cs_sites (range k ×ˢ range n) (fun p => si a p.2 p.1) (fun p hp p' hp' e => ?_) V i j D.M0 (tL0 D) ?_ h
  · rw [mem_coe, mem_product, mem_range, mem_range] at hp hp'
    exact Prod.ext (cast_inj (by omega) (by omega) (congrArg (fun x : Tx n t => x.2.2) e))
      (cast_inj hp.2 hp'.2 (congrArg (fun x : Tx n t => x.2.1) e))
  · rw [card_product, card_range, card_range, sq]; push_cast
    exact mul_le_mul (le_trans (by exact_mod_cast hk) D.ht) D.hn (Nat.cast_nonneg _) (tL0 D)

theorem lM (D : Dat V M l L) : l * M ≤ L * M :=
  mul_le_mul_of_nonneg_right (by rw [← D.hl]; nlinarith [D.l1]) D.M0

/-- Second links across the first axis. -/
theorem w1_a (D : Dat V M l L) {a b c : ℕ} (ha : a < n) (hb : b < n) (hc : c < t) :
    ‖tww V 1 a b c - tww V 1 0 b c‖ ≤ ∑ a' ∈ range a, sg' V 0 1 a' b c := by
  refine teleQ (f := fun a => tww V 1 a b c) fun j hj => le_of_eq ?_
  rw [s01 V c (by omega) hb (Or.inl (by omega)), D.comb.c0 (by omega) hb hc]
  rcases Nat.lt_or_ge (b + 1) n with h | h
  · rw [D.comb.c0 (by omega) h hc, one_mul, mul_one]
  · have : b + 1 = n := by omega
    rw [this, ww_n1, D.comb.c0 (by omega) (by omega) hc, one_mul, mul_one]

/-- Third links across the first axis. -/
theorem w2_a (D : Dat V M l L) {a b c : ℕ} (ha : a < n) (hb : b < n) (hc : c < t) :
    ‖tww V 2 a b c - tww V 2 0 b c‖ ≤ ∑ a' ∈ range a, sg' V 0 2 a' b c := by
  refine teleQ (f := fun a => tww V 2 a b c) fun j hj => le_of_eq ?_
  rw [s02, D.comb.c0 (by omega) hb hc]
  rcases Nat.lt_or_ge (c + 1) t with h | h
  · rw [D.comb.c0 (by omega) hb h, one_mul, mul_one]
  · have : c + 1 = t := by omega
    rw [this, ww_n2, D.comb.c0 (by omega) hb (by omega), one_mul, mul_one]

/-- Third links across the second axis. -/
theorem w2_b (D : Dat V M l L) {b c : ℕ} (hb : b < n) (hc : c < t) :
    ‖tww V 2 0 b c - tww V 2 0 0 c‖ ≤ ∑ b' ∈ range b, sg' V 1 2 0 b' c := by
  refine teleQ (f := fun b => tww V 2 0 b c) fun j hj => le_of_eq ?_
  rw [s12, D.comb.c1 (by omega) hc]
  rcases Nat.lt_or_ge (c + 1) t with h | h
  · rw [D.comb.c1 (by omega) h, one_mul, mul_one]
  · have : c + 1 = t := by omega
    rw [this, ww_n2, D.comb.c1 (by omega) (by omega), one_mul, mul_one]

theorem w2_all (D : Dat V M l L) {a b c : ℕ} (ha : a < n) (hb : b < n) (hc : c < t) : ‖tww V 2 a b c - tww V 2 0 0 c‖ ≤ 2 * (l * M) := by
  have x := (w2_a D ha hb hc).trans (lineA D D.h02 ha.le b c)
  have y := (w2_b D hb hc).trans (lineB D D.h12 hb.le 0 c)
  rw [← sub_add_sub_cancel _ (tww V 2 0 b c)]
  linarith [norm_add_le (tww V 2 a b c - tww V 2 0 b c) (tww V 2 0 b c - tww V 2 0 0 c)]

/-- `x y - z w` with `y` and `z` close to one. -/
theorem swap_near {x z w : ℍ[ℝ]} (hw : ‖w‖ = 1) : ‖w - x‖ ≤ ‖x * 1 - z * w‖ + ‖z - 1‖ := by
  have : w - x = -(x * 1 - z * w) - (z - 1) * w := by noncomm_ring
  rw [this]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg, norm_mul, hw, mul_one (‖z - 1‖)]

/-- First holonomy along the second axis. -/
theorem w0_b (D : Dat V M l L) {N b c : ℕ} (hN : N + 1 = n) (hb : b < n) (hc : c < t) :
    ‖tww V 0 N b c - tww V 0 N 0 c‖ ≤ L * M := by
  refine le_trans (teleQ (f := fun b => tww V 0 N b c) (r := fun b => ∑ a ∈ range n, sg' V 0 1 a b c) fun j hj => ?_) (planeAB D D.h01 hb.le c)
  have s := s01 V c (show N < n by omega) (show j < n by omega) (Or.inr (by omega))
  rw [hN, ww_n0, D.comb.c1 (by omega) hc] at s
  have w := w1_a D (show N < n by omega) (show j < n by omega) hc
  rw [D.comb.c1 (by omega) hc] at w
  rw [show range n = range (N + 1) by rw [hN], sum_range_succ, s]
  linarith [swap_near (x := tww V 0 N j c) (z := tww V 1 N j c) (ww_norm V 0 N (j + 1) c)]

/-- First holonomy along the third axis. -/
theorem w0_c (D : Dat V M l L) {N c : ℕ} (hN : N + 1 = n) (hc : c < t) : ‖tww V 0 N 0 c - tww V 0 N 0 0‖ ≤ L * M := by
  refine le_trans (teleQ (f := fun c => tww V 0 N 0 c) (r := fun c => ∑ a ∈ range n, sg' V 0 2 a 0 c) fun j hj => ?_) (planeAC D D.h02 hc.le 0)
  have s := s02 V N 0 j
  rw [hN, ww_n0, D.comb.c2 (by omega) (by omega)] at s
  have w := w2_a D (show N < n by omega) (show 0 < n by omega) (show j < t by omega)
  rw [D.comb.c2 (by omega) (by omega)] at w
  rw [show range n = range (N + 1) by rw [hN], sum_range_succ, s]
  linarith [swap_near (x := tww V 0 N 0 j) (z := tww V 2 N 0 j) (ww_norm V 0 N 0 (j + 1))]

/-- Second holonomy along the third axis. -/
theorem w1_c (D : Dat V M l L) {N c : ℕ} (hN : N + 1 = n) (hc : c < t) : ‖tww V 1 0 N c - tww V 1 0 N 0‖ ≤ L * M := by
  refine le_trans (teleQ (f := fun c => tww V 1 0 N c) (r := fun c => ∑ b ∈ range n, sg' V 1 2 0 b c) fun j hj => ?_) (planeBC D D.h12 hc.le 0)
  have s := s12 V 0 N j
  rw [hN, ww_n1, D.comb.c2 (by omega) (by omega)] at s
  have w := w2_b D (show N < n by omega) (show j < t by omega)
  rw [D.comb.c2 (by omega) (by omega)] at w
  rw [show range n = range (N + 1) by rw [hN], sum_range_succ, s]
  linarith [swap_near (x := tww V 1 0 N j) (z := tww V 2 0 N j) (ww_norm V 1 0 N (j + 1))]

omit [NeZero n] [NeZero t] in
theorem one_sg {F : ℝ} (V : Fin 3 → Tx n t → SU) (i j : Fin 3) (a b c : ℕ) (hF : 0 ≤ F) [Fintype (Tx n t)]
    (h : ∑ x, ‖Fd V i j x‖ ^ 2 ≤ F ^ 2) : sg' V i j a b c ≤ F :=
  abs_le_of_sq_le_sq' ((single_le_sum (f := fun x => ‖Fd V i j x‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ _)).trans h) hF |>.2

/-- Replacing two factors in a relation. -/
theorem rel_near {p p' q q' : ℍ[ℝ]} (e : ℝ) (he : |e| = 1) (hq : ‖q‖ = 1) (hp : ‖p‖ = 1) :
    ‖p * q + (e : ℍ[ℝ]) * (q * p)‖ ≤ ‖p' * q + (e : ℍ[ℝ]) * (q' * p)‖ + ‖p' - p‖ + ‖q' - q‖ := by
  have : p * q + (e : ℍ[ℝ]) * (q * p) = (p' * q + (e : ℍ[ℝ]) * (q' * p)) - (p' - p) * q - (e : ℍ[ℝ]) * ((q' - q) * p) := by noncomm_ring
  rw [this]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add le_rfl ?_)) ?_)
  · rw [norm_mul, hq, mul_one]
  · rw [norm_mul, norm_mul, hp, mul_one, Quaternion.norm_coe, Real.norm_eq_abs, he, one_mul]

end est
end P4
