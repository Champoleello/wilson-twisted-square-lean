import P4Uniform.ZLev
import P4Uniform.ZCount

/-!
# The spectrum of the transfer operator for `β ≥ C n⁵`
-/

open Finset Filter MeasureTheory
set_option linter.unusedSectionVars false

namespace P4.Tor

/-- The hypothesis of the main estimate holds for `β ≥ C n⁵`. -/
theorem big_beta {B K : ℝ} (B0 : 0 ≤ B) (K0 : 0 ≤ K) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) (β : ℝ), 1 ≤ n → C * (n : ℝ) ^ 5 ≤ β → B * (K * n + Real.log β) ^ 5 ≤ β := by
  obtain ⟨d, d0, hd⟩ : ∃ d : ℝ, 0 < d ∧ B * (2 * d) ^ 5 ≤ 1 := by
    refine ⟨1 / (2 * (B + 1)), by positivity, ?_⟩
    have e : 2 * (1 / (2 * (B + 1))) = 1 / (B + 1) := by field_simp
    have h1 : 1 / (B + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    have h2 : (1 / (B + 1)) ^ 5 ≤ 1 / (B + 1) := pow_le_of_le_one (by positivity) h1 (by norm_num)
    rw [e]
    calc B * (1 / (B + 1)) ^ 5 ≤ B * (1 / (B + 1)) := mul_le_mul_of_nonneg_left h2 B0
      _ = B / (B + 1) := by ring
      _ ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have ev := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 5 by norm_num)).bound d0
  obtain ⟨b, hb⟩ := eventually_atTop.1 ev
  refine ⟨max 1 (max b ((K / d) ^ 5)), le_max_left _ _, fun n β hn h => ?_⟩
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have n5 : (1 : ℝ) ≤ (n : ℝ) ^ 5 := one_le_pow₀ n1
  have C1 : 1 ≤ max 1 (max b ((K / d) ^ 5)) := le_max_left _ _
  have c1 : max 1 (max b ((K / d) ^ 5)) ≤ β := le_trans (le_mul_of_one_le_right (by linarith) n5) h
  have β1 : 1 ≤ β := C1.trans c1
  have β0 : 0 < β := by linarith
  have hl := hb β (((le_max_left _ _).trans (le_max_right _ _)).trans c1)
  have l0 := Real.log_nonneg β1
  obtain ⟨u, hu⟩ : ∃ u, u = β ^ (1 / 5 : ℝ) := ⟨_, rfl⟩
  have u0 : 0 ≤ u := by rw [hu]; positivity
  have u5 : u ^ 5 = β := by rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul β0.le]; norm_num
  rw [Real.norm_of_nonneg l0, Real.norm_of_nonneg (by positivity), ← hu] at hl
  have k : K * n ≤ d * u := by
    have : (K / d * n) ^ 5 ≤ u ^ 5 := by
      rw [u5, mul_pow]
      exact (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)).trans h
    have := le_of_pow_le_pow_left₀ (by norm_num) u0 this
    calc K * n = d * (K / d * n) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left this d0.le
  calc B * (K * n + Real.log β) ^ 5 ≤ B * (2 * d * u) ^ 5 := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 5) B0
    _ = B * (2 * d) ^ 5 * β := by rw [mul_pow, u5]; ring
    _ ≤ 1 * β := mul_le_mul_of_nonneg_right hd β0.le
    _ = β := one_mul _

/-- Convergence of one moment. -/
theorem moment (ν : Measure SU2) [ν.IsHaarMeasure] [IsProbabilityMeasure ν] (T : ℕ → ℕ) (hT : ∀ n, n ≤ T n) (K : ℕ) (hK : ∀ n, 1 ≤ n → T n ≤ K * n) {κ : ℝ}
    (hκ : Tendsto (fun n : ℕ => (T n : ℝ) / n) atTop (nhds κ)) {ε : ℝ} (e0 : 0 < ε) :
    ∃ (C : ℝ) (N : ℕ), 1 ≤ C ∧ ∀ (n : ℕ) [NeZero n], N ≤ n → ∀ β : ℝ, C * (n : ℝ) ^ 5 ≤ β →
      ∀ (z : ℕ → ℝ), (∀ m, ENNReal.ofReal (z m) = Zp ν n (m + 2) β) → (∀ m, 0 ≤ z m) → ∀ m, m + 2 = T n → |z m / L0 n β ^ T n - ∑' a, Real.exp (-(κ * Ea a))| ≤ ε := by
  obtain ⟨A, D, D1, A0, H⟩ := Zp_main ν
  obtain ⟨C, C1, hC⟩ := big_beta A0 (Nat.cast_nonneg K)
  obtain ⟨S, hS⟩ : ∃ S, S = ∑' a, Real.exp (-(κ * Ea a)) := ⟨_, rfl⟩
  have S0 : 0 ≤ S := hS ▸ tsum_nonneg fun _ => (Real.exp_pos _).le
  have fl := free_limit T hT hκ
  rw [← hS] at fl
  obtain ⟨N1, h1⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 fl (min 1 (ε / 2)) (by positivity))
  obtain ⟨N2, h2⟩ := exists_nat_gt ((S + 1) * D / (ε / 2))
  refine ⟨C, max N1 (max N2 1), C1, fun n _ hn β hβ z hz z0 m hm => ?_⟩
  have n1 : 1 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have n1' : (1 : ℝ) ≤ n := by exact_mod_cast n1
  have β1 : 1 ≤ β := le_trans C1 (le_trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ n1')) hβ)
  have l0 := Real.log_nonneg β1
  have Kn : (T n : ℝ) ≤ K * n := by exact_mod_cast hK n n1
  have nT : (n : ℝ) ≤ T n := by exact_mod_cast hT n
  obtain ⟨M, hM⟩ : ∃ M, M = (K : ℝ) * n + Real.log β := ⟨_, rfl⟩
  have M1 : (n : ℝ) ≤ M := by linarith
  have M0 : 0 < M := by linarith
  haveI : NeZero (m + 2) := ⟨by omega⟩
  obtain ⟨lo, up⟩ := H n (m + 2) M β (by rw [hm]; exact hT n) (by omega) (by rw [hm]; linarith) (by linarith) β1 (by nlinarith [Nat.cast_nonneg (α := ℝ) K]) (by rw [hM]; exact hC n β n1 hβ)
  rw [← hz m] at lo up
  have Lp : 0 < L0 n β ^ (m + 2) := pow_pos (L0_pos n (by linarith)) _
  have Z1 := ZF_one (n := n) (t := m + 2)
  have zf : ZF n (m + 2) = ∑' a, fw (xX n (T n)) a := by rw [ZF_tsum, hm]
  have h3 := h1 n ((le_max_left _ _).trans hn)
  rw [Real.dist_eq, ← zf] at h3
  have ZS : ZF n (m + 2) ≤ S + 1 := by linarith [(abs_lt.1 (h3.trans_le (min_le_left _ _))).2]
  have small : ZF n (m + 2) * (D / M) ≤ ε / 2 := by
    have hn2 : (N2 : ℝ) ≤ n := by exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans hn
    have : (S + 1) * D ≤ ε / 2 * M := by
      rw [div_lt_iff₀ (by positivity)] at h2
      nlinarith
    calc _ ≤ (S + 1) * (D / M) := mul_le_mul_of_nonneg_right ZS (by positivity)
      _ = (S + 1) * D / M := by ring
      _ ≤ _ := (div_le_iff₀ M0).2 this
  have up' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 up
  have lo' := (ENNReal.ofReal_le_ofReal_iff (z0 m)).1 lo
  rw [← hS, ← hm]
  have a1 : z m / L0 n β ^ (m + 2) ≤ ZF n (m + 2) * (1 + D / M) := (div_le_iff₀ Lp).2 (by linarith)
  have a2 : ZF n (m + 2) * (1 - D / M) ≤ z m / L0 n β ^ (m + 2) := (le_div_iff₀ Lp).2 (by linarith)
  have h4 := abs_lt.1 (h3.trans_le (min_le_right _ _))
  rw [abs_le]; constructor <;> linarith [h4.1, h4.2]

theorem Ea_zero : Ea 0 = 0 := by simp [Ea]

theorem Ea_ge {a : QQm →₀ ℕ} (h : a ≠ 0) : Real.pi ≤ Ea a := by
  obtain ⟨q, hq⟩ := Finsupp.support_nonempty_iff.2 h
  have p := Real.pi_pos
  have m1 : (1 : ℝ) ≤ a q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hq)
  have := single_le_sum (f := fun q => (a q : ℝ) * en q) (fun q _ => mul_nonneg (Nat.cast_nonneg _) (p.le.trans (en_ge q))) hq
  refine le_trans ?_ this
  nlinarith [en_ge q]

theorem lev_iff (x : ℝ) (a : QQm →₀ ℕ) : Real.exp (-(2 * x)) ≤ Real.exp (-(2 * Ea a)) ↔ Ea a ≤ x := by
  rw [Real.exp_le_exp]; constructor <;> intro h <;> linarith

/-- Finitely many levels below any energy. -/
theorem lev_fin (x : ℝ) : {a | Ea a ≤ x}.Finite := by
  have := fin_ge (Ea_summable (κ := 2) (by norm_num)) (Real.exp_pos (-(2 * x)))
  simpa only [lev_iff] using this

theorem lev_one {x : ℝ} (h0 : 0 ≤ x) (h : x < Real.pi) : {a | Ea a ≤ x}.ncard = 1 := by
  have : {a | Ea a ≤ x} = {0} := by
    ext a; simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    refine ⟨fun q => ?_, fun q => by rw [q, Ea_zero]; exact h0⟩
    by_contra r; linarith [Ea_ge r]
  rw [this, Set.ncard_singleton]

/-- A window without levels. -/
theorem lev_gap {x : ℝ} (hx : ∀ a, Ea a ≠ x) : ∃ δ, 0 < δ ∧ δ ≤ 1 ∧ ∀ a, Ea a < x - δ ∨ x + δ < Ea a := by
  have F := lev_fin (x + 1)
  obtain ⟨d, hd, H⟩ : ∃ d, 0 < d ∧ ∀ a ∈ F.toFinset, d ≤ |Ea a - x| := by
    rcases F.toFinset.eq_empty_or_nonempty with q | q
    · exact ⟨1, one_pos, fun a ha => by rw [q] at ha; simp at ha⟩
    · obtain ⟨a, -, ha⟩ := F.toFinset.exists_min_image (fun a => |Ea a - x|) q
      exact ⟨|Ea a - x|, abs_pos.2 (sub_ne_zero.2 (hx a)), ha⟩
  have m1 := min_le_left (d / 2) (1 / 2)
  have m2 := min_le_right (d / 2) (1 / 2)
  refine ⟨min (d / 2) (1 / 2), by positivity, by linarith, fun a => ?_⟩
  by_cases q : Ea a ≤ x + 1
  · have := H a (F.mem_toFinset.2 q)
    rcases le_abs.1 this with r | r
    · right; linarith
    · left; linarith
  · right; linarith [not_le.1 q]

/-- Counting for the normalized eigenvalues. -/
theorem count_x (ν : Measure SU2) [ν.IsHaarMeasure] [IsProbabilityMeasure ν] {x : ℝ} (hx : ∀ a, Ea a ≠ x) : ∃ (C : ℝ) (N : ℕ), 1 ≤ C ∧ ∀ (n : ℕ) [NeZero n], N ≤ n → ∀ β : ℝ, C * (n : ℝ) ^ 5 ≤ β →
    ∀ (z : ℕ → ℝ), (∀ m, ENNReal.ofReal (z m) = Zp ν n (m + 2) β) → (∀ m, 0 ≤ z m) → ∀ (ι : Type) (l : ι → ℝ), (∀ m, HasSum (fun i => l i ^ (m + 2)) (z m)) →
      {i | Real.exp (-(2 * x)) ≤ (l i / L0 n β) ^ (2 * n)}.Finite ∧ {i | Real.exp (-(2 * x)) ≤ (l i / L0 n β) ^ (2 * n)}.ncard = {a | Ea a ≤ x}.ncard := by
  obtain ⟨N0, η, e0, H⟩ := count.{0} (s := fun a => Real.exp (-(2 * Ea a))) (fun a => (Real.exp_pos _).le) (Ea_summable (by norm_num)) (Real.exp_pos (-(2 * x)))
    fun a h => hx a (by have := Real.exp_injective h; linarith)
  have M := fun k : ℕ => moment ν (fun n => 2 * (k + 1) * n) (fun n => by nlinarith) (2 * (k + 1)) (fun n _ => le_rfl) (κ := 2 * (k + 1)) (by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    push_cast; field_simp) e0
  choose C N C1 hM using M
  refine ⟨1 + ∑ k ∈ range (N0 + 1), C k, 1 + ∑ k ∈ range (N0 + 1), N k, by linarith [sum_nonneg fun k (_ : k ∈ range (N0 + 1)) => zero_le_one.trans (C1 k)], fun n _ hn β hβ z hz z0 ι l hl => ?_⟩
  have hc := H ι (fun i => (l i / L0 n β) ^ (2 * n)) (fun i => by rw [pow_mul]; positivity) fun k k1 k2 => by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have jm : j ∈ range (N0 + 1) := mem_range.2 (by omega)
    have n1 : 1 ≤ n := by omega
    have hN : N j ≤ n := by have := single_le_sum (f := N) (fun _ _ => Nat.zero_le _) jm; omega
    have hC : C j * (n : ℝ) ^ 5 ≤ β := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) hβ
      linarith [single_le_sum (f := C) (fun k _ => zero_le_one.trans (C1 k)) jm]
    have q2 : 2 ≤ 2 * (j + 1) * n := by nlinarith
    obtain ⟨m, hm⟩ : ∃ m, m + 2 = 2 * (j + 1) * n := ⟨2 * (j + 1) * n - 2, by omega⟩
    have B := hM j n hN β hC z hz z0 m hm
    have hs := (hl m).div_const (L0 n β ^ (m + 2))
    have e1 : ∀ i, ((l i / L0 n β) ^ (2 * n)) ^ (j + 1) = l i ^ (m + 2) / L0 n β ^ (m + 2) := fun i => by
      rw [← pow_mul, ← div_pow, hm]; congr 1; ring
    have e2 : ∀ a, Real.exp (-(2 * Ea a)) ^ (j + 1) = Real.exp (-(2 * ((j : ℝ) + 1) * Ea a)) := fun a => by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    simp only [e1, e2]
    refine ⟨hs.summable, ?_⟩
    rw [hs.tsum_eq, hm]; exact B
  simpa only [lev_iff] using hc

theorem pw1 {w r e y : ℝ} (h1 : 0 ≤ e) (h2 : 0 ≤ w) (h3 : r ≤ 0) (h4 : y ≤ w) : y ≤ w - w * r + e * w := by nlinarith [mul_nonneg h1 h2, mul_nonneg h2 (neg_nonneg.2 h3)]
theorem pw2 {w r e : ℝ} (h2 : 0 ≤ w) (h3 : r ≤ 1 + e) : 0 ≤ w - w * r + e * w := by nlinarith [mul_nonneg h2 (sub_nonneg.2 h3)]

set_option maxHeartbeats 1000000 in
/-- **Spectrum from the partition functions.** -/
theorem levels_abs (ν : Measure SU2) [ν.IsHaarMeasure] [IsProbabilityMeasure ν] {x : ℝ} (x0 : 0 ≤ x) (hx : ∀ a, Ea a ≠ x) :
    ∃ (C : ℝ) (N : ℕ), 1 ≤ C ∧ ∀ (n : ℕ) [NeZero n], N ≤ n → ∀ β : ℝ, C * (n : ℝ) ^ 5 ≤ β →
    ∀ (z : ℕ → ℝ), (∀ m, ENNReal.ofReal (z m) = Zp ν n (m + 2) β) → (∀ m, 0 ≤ z m) → ∀ (ι : Type) (l : ι → ℝ), (∀ m, HasSum (fun i => l i ^ (m + 2)) (z m)) →
      ∃ i0, 0 < l i0 ∧ (∀ i, i ≠ i0 → |l i| < l i0) ∧ {i | l i0 * Real.exp (-(x / n)) ≤ |l i|}.Finite ∧ {i | l i0 * Real.exp (-(x / n)) ≤ |l i|}.ncard = {a | Ea a ≤ x}.ncard ∧
        ∀ i, l i0 * Real.exp (-(x / n)) ≤ |l i| → 0 < l i := by
  obtain ⟨δ, d0, d1, hδ⟩ := lev_gap hx
  have p3 := Real.two_le_pi
  have dx : δ ≤ x := by
    have := hδ 0; rw [Ea_zero] at this
    rcases this with h | h <;> linarith
  have c1 : {a | Ea a ≤ x - δ}.ncard = {a | Ea a ≤ x}.ncard := by
    congr 1; ext a; simp only [Set.mem_setOf_eq]; constructor
    · intro h; linarith
    · intro h; rcases hδ a with q | q <;> linarith
  have c2 : {a | Ea a ≤ x + δ}.ncard = {a | Ea a ≤ x}.ncard := by
    congr 1; ext a; simp only [Set.mem_setOf_eq]; constructor
    · intro h; rcases hδ a with q | q <;> linarith
    · intro h; linarith
  have ne0 : ∀ y, y ≠ 0 → y < Real.pi → ∀ a, Ea a ≠ y := fun y h h' a q => by
    by_cases r : a = 0
    · rw [r, Ea_zero] at q; exact h q.symm
    · linarith [Ea_ge r]
  obtain ⟨C1, N1, k1, H1⟩ := count_x ν (x := x - δ) fun a h => by rcases hδ a with q | q <;> linarith
  obtain ⟨C2, N2, k2, H2⟩ := count_x ν (x := x + δ) fun a h => by rcases hδ a with q | q <;> linarith
  obtain ⟨C3, N3, k3, H3⟩ := count_x ν (x := δ) (ne0 _ d0.ne' (by linarith))
  obtain ⟨C4, N4, k4, H4⟩ := count_x ν (x := -δ) (ne0 _ (by linarith) (by linarith))
  obtain ⟨P, hP⟩ : ∃ P, P = ∑' a, Real.exp (-(2 * Ea a)) := ⟨_, rfl⟩
  have P0 : 0 ≤ P := hP ▸ tsum_nonneg fun _ => (Real.exp_pos _).le
  obtain ⟨y, hy⟩ : ∃ y, y = Real.exp (-(2 * (x + δ))) := ⟨_, rfl⟩
  have y0 : 0 < y := hy ▸ Real.exp_pos _
  have y1 : y ≤ 1 := by rw [hy]; exact Real.exp_le_one_iff.2 (by linarith)
  obtain ⟨C5, N5, k5, H5⟩ := moment ν (fun n => 2 * n) (fun n => by omega) 2 (fun n _ => le_rfl) (κ := 2) (by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    push_cast; field_simp) (show 0 < y / 8 by positivity)
  obtain ⟨C6, N6, k6, H6⟩ := moment ν (fun n => 2 * n + 1) (fun n => by omega) 3 (fun n _ => by omega) (κ := 2) (by
    have i : Tendsto (fun n : ℕ => 2 + ((n : ℝ))⁻¹) atTop (nhds (2 + 0)) := tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [add_zero] at i
    refine i.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    push_cast; field_simp) (show 0 < y / 8 by positivity)
  obtain ⟨N7, h7⟩ := exists_nat_gt (8 * (P + 1) / y)
  rw [← hP] at H5 H6
  refine ⟨C1 + C2 + C3 + C4 + C5 + C6, N1 + N2 + N3 + N4 + N5 + N6 + N7 + 2, by linarith, fun n _ hn β hβ z hz z0 ι l hl => ?_⟩
  have n5 : (0 : ℝ) ≤ (n : ℝ) ^ 5 := by positivity
  have cc : ∀ C, C ≤ C1 + C2 + C3 + C4 + C5 + C6 → C * (n : ℝ) ^ 5 ≤ β := fun C h => (mul_le_mul_of_nonneg_right h n5).trans hβ
  obtain ⟨f1, g1⟩ := H1 n (by omega) β (cc _ (by linarith)) z hz z0 ι l hl
  obtain ⟨f2, g2⟩ := H2 n (by omega) β (cc _ (by linarith)) z hz z0 ι l hl
  obtain ⟨f3, g3⟩ := H3 n (by omega) β (cc _ (by linarith)) z hz z0 ι l hl
  obtain ⟨f4, g4⟩ := H4 n (by omega) β (cc _ (by linarith)) z hz z0 ι l hl
  obtain ⟨m, hnn⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have M5 := H5 n (by omega) β (cc _ (by linarith)) z hz z0 (2 * m) (by omega)
  have M6 := H6 n (by omega) β (cc _ (by linarith)) z hz z0 (2 * m + 1) (by omega)
  have nr : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have n7 : 8 * (P + 1) < y * n := by
    have : (N7 : ℝ) ≤ n := by exact_mod_cast (by omega : N7 ≤ n)
    rw [div_lt_iff₀ y0] at h7; nlinarith
  have β0 : 0 < β := by
    have : (0 : ℝ) < C1 * (n : ℝ) ^ 5 := by positivity
    exact this.trans_le (cc _ (by linarith))
  obtain ⟨L, hL⟩ : ∃ L, L = L0 n β := ⟨_, rfl⟩
  have Lp : 0 < L := hL ▸ L0_pos n β0
  rw [← hL] at M5 M6 f1 g1 f2 g2 f3 g3 f4 g4
  -- normalized eigenvalues
  obtain ⟨r, hr⟩ : ∃ r : ι → ℝ, r = fun i => l i / L := ⟨_, rfl⟩
  have hri : ∀ i, l i / L = r i := fun i => by rw [hr]
  simp only [hri] at f1 g1 f2 g2 f3 g3 f4 g4
  have lr : ∀ i, l i = L * r i := fun i => by rw [hr]; field_simp
  have w0 : ∀ i, 0 ≤ r i ^ (2 * n) := fun i => by rw [pow_mul]; positivity
  have wa : ∀ i, r i ^ (2 * n) = |r i| ^ (2 * n) := fun i => by rw [pow_mul, pow_mul, sq_abs]
  have n2 : 2 * n ≠ 0 := by omega
  -- thresholds
  have ex : ∀ s : ℝ, Real.exp (-(2 * s)) = Real.exp (-(s / n)) ^ (2 * n) := fun s => by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp
  have th : ∀ s i, Real.exp (-(2 * s)) ≤ r i ^ (2 * n) ↔ Real.exp (-(s / n)) ≤ |r i| := fun s i => by
    rw [ex, wa]; exact pow_le_pow_iff_left₀ (Real.exp_pos _).le (abs_nonneg _) n2
  simp only [th] at f1 g1 f2 g2 f3 g3 f4 g4
  rw [lev_one d0.le (by linarith)] at g3
  have e4 : {a | Ea a ≤ -δ} = ∅ := by
    ext a; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
    by_cases q : a = 0
    · rw [q, Ea_zero]; linarith
    · linarith [Ea_ge q]
  rw [e4, Set.ncard_empty, Set.ncard_eq_zero f4] at g4
  have top : ∀ i, |r i| < Real.exp (δ / n) := fun i => by
    by_contra h
    have : i ∈ {i | Real.exp (-(-δ / n)) ≤ |r i|} := by
      change Real.exp (-(-δ / n)) ≤ |r i|
      rw [neg_div, neg_neg]; exact not_lt.1 h
    rw [g4] at this; exact this
  obtain ⟨i0, hi0⟩ := Set.ncard_eq_one.1 g3
  have m0 : Real.exp (-(δ / n)) ≤ |r i0| := by 
    have : i0 ∈ {i | Real.exp (-(δ / n)) ≤ |r i|} := by rw [hi0]; rfl
    exact this
  have m1 : ∀ i, i ≠ i0 → |r i| < Real.exp (-(δ / n)) := fun i h => by
    by_contra q
    have : i ∈ {i | Real.exp (-(δ / n)) ≤ |r i|} := not_lt.1 q
    rw [hi0] at this; exact h this
  -- positivity
  have pos : ∀ j, Real.exp (-((x + δ) / n)) ≤ |r j| → 0 < r j := fun j hj => by
    by_contra q
    have q := not_lt.1 q
    have wj : y ≤ r j ^ (2 * n) := by rw [hy]; exact (th _ _).2 hj
    have s1 := (hl (2 * m)).div_const (L ^ (2 * m + 2))
    have s2 := (hl (2 * m + 1)).div_const (L ^ (2 * m + 1 + 2))
    have t1 : ∀ i, l i ^ (2 * m + 2) / L ^ (2 * m + 2) = r i ^ (2 * n) := fun i => by rw [← div_pow, hri]; congr 1; omega
    have t2 : ∀ i, l i ^ (2 * m + 1 + 2) / L ^ (2 * m + 1 + 2) = r i ^ (2 * n) * r i := fun i => by rw [← div_pow, hri, ← pow_succ]; congr 1; omega
    simp only [t1] at s1
    simp only [t2] at s2
    have e1 : z (2 * m) / L ^ (2 * m + 2) = z (2 * m) / L ^ (2 * n) := by rw [show 2 * m + 2 = 2 * n by omega]
    have e2 : z (2 * m + 1) / L ^ (2 * m + 1 + 2) = z (2 * m + 1) / L ^ (2 * n + 1) := by rw [show 2 * m + 1 + 2 = 2 * n + 1 by omega]
    rw [e1] at s1
    rw [e2] at s2
    have a1 := abs_le.1 M5
    have a2 := abs_le.1 M6
    -- pointwise lower bound
    have ed : Real.exp (δ / n) ≤ 1 + 2 * (1 / n) := by
      have d' : δ / n ≤ 1 / n := by gcongr
      have i1 : (1 : ℝ) / n ≤ 1 := (div_le_one nr).2 (by exact_mod_cast (by omega : 1 ≤ n))
      have nn : (0 : ℝ) ≤ 1 / n := by positivity
      have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := 1 / n) (by rw [abs_of_nonneg nn]; exact i1))).2
      have mo := Real.exp_le_exp.2 d'
      nlinarith
    classical
    have pw : ∀ i, (if i = j then y else 0) ≤ r i ^ (2 * n) - r i ^ (2 * n) * r i + 2 * (1 / n) * r i ^ (2 * n) := fun i => by
      have nn : (0 : ℝ) ≤ 2 * (1 / n) := by positivity
      split_ifs with h
      · subst h; exact pw1 nn (w0 i) q wj
      · have : r i ≤ 1 + 2 * (1 / n) := (le_abs_self _).trans ((top i).le.trans ed)
        exact pw2 (w0 i) this
    have big := hasSum_le pw (hasSum_ite_eq j y) ((s1.sub s2).add (s1.mul_left (2 * (1 / (n : ℝ)))))
    have b1 : z (2 * m) / L ^ (2 * n) ≤ P + 1 := by linarith
    have b2 : 2 * (1 / (n : ℝ)) * (z (2 * m) / L ^ (2 * n)) ≤ y / 4 := by
      refine (mul_le_mul_of_nonneg_left b1 (by positivity)).trans ?_
      rw [show 2 * (1 / (n : ℝ)) * (P + 1) = 2 * (P + 1) / n by ring, div_le_iff₀ nr]; linarith
    linarith
  have dn : δ / n ≤ (x + δ) / n := by gcongr; linarith
  have r0 : 0 < r i0 := pos i0 ((Real.exp_le_exp.2 (neg_le_neg dn)).trans m0)
  rw [abs_of_pos r0] at m0
  have r0' : r i0 < Real.exp (δ / n) := (le_abs_self _).trans_lt (top i0)
  have conv : ∀ i, l i0 * Real.exp (-(x / n)) ≤ |l i| ↔ r i0 * Real.exp (-(x / n)) ≤ |r i| := fun i => by
    rw [lr i, lr i0, abs_mul, abs_of_pos Lp, mul_assoc]; exact mul_le_mul_iff_right₀ Lp
  have i1 : {i | Real.exp (-((x - δ) / n)) ≤ |r i|} ⊆ {i | l i0 * Real.exp (-(x / n)) ≤ |l i|} := fun i hi => by
    refine (conv i).2 (le_trans ?_ hi)
    refine (mul_le_mul_of_nonneg_right r0'.le (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [← Real.exp_add]; congr 1; ring
  have i2 : {i | l i0 * Real.exp (-(x / n)) ≤ |l i|} ⊆ {i | Real.exp (-((x + δ) / n)) ≤ |r i|} := fun i hi => by
    refine le_trans ?_ ((conv i).1 hi)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right m0 (Real.exp_pos _).le)
    rw [← Real.exp_add]; congr 1; ring
  have F := f2.subset i2
  refine ⟨i0, by rw [lr]; positivity, fun i hi => ?_, F, le_antisymm ?_ ?_, fun i hi => ?_⟩
  · rw [lr i, lr i0, abs_mul, abs_of_pos Lp]
    exact mul_lt_mul_of_pos_left ((m1 i hi).trans_le m0) Lp
  · rw [← c2, ← g2]; exact Set.ncard_le_ncard i2 f2
  · rw [← c1, ← g1]; exact Set.ncard_le_ncard i1 F
  · rw [lr]; exact mul_pos Lp (pos i (i2 hi))

end P4.Tor
