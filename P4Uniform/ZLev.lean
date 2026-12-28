import P4Uniform.ZMain
import P4Uniform.ZFock
import Mathlib.Data.ZMod.ValMinAbs

/-!
# Limit of the free levels
-/

open Finset Filter
set_option linter.unusedSectionVars false

namespace P4.Tor

/-- Momenta of the free field on the unit torus with colour dependent twist. -/
abbrev QQm := Fin 3 × ℤ × ℤ

/-- Squared momentum in units of `2π`. -/
noncomputable def qs (q : QQm) : ℝ := ((q.2.1 : ℝ) + th q.1 0) ^ 2 + ((q.2.2 : ℝ) + th q.1 1) ^ 2

/-- Energies of one quantum: `2π |k + θ_c|`. -/
noncomputable def en (q : QQm) : ℝ := 2 * Real.pi * √(qs q)

theorem th_or (c : Fin 3) (i : Fin 2) : th c i = 0 ∨ th c i = 1 / 2 := by
  fin_cases i
  · change (if c = 0 then (0 : ℝ) else 1 / 2) = 0 ∨ (if c = 0 then (0 : ℝ) else 1 / 2) = 1 / 2; split_ifs <;> simp
  · change (if c = 1 then (0 : ℝ) else 1 / 2) = 0 ∨ (if c = 1 then (0 : ℝ) else 1 / 2) = 1 / 2; split_ifs <;> simp

theorem th_half (c : Fin 3) : th c 0 = 1 / 2 ∨ th c 1 = 1 / 2 := by
  by_cases h : c = 0
  · right; subst h; simp [th]
  · left; simp [th, h]

theorem half_sq (i : ℤ) : (1 / 4 : ℝ) ≤ ((i : ℝ) + 1 / 2) ^ 2 := by
  have : (0 : ℝ) ≤ (i : ℝ) * (i + 1) := by
    rcases le_or_gt 0 i with h | h
    · have : (0 : ℝ) ≤ i := by exact_mod_cast h
      positivity
    · have : (i : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
      nlinarith
  nlinarith

theorem qs_ge (q : QQm) : 1 / 4 ≤ qs q := by
  unfold qs
  rcases th_half q.1 with h | h <;> rw [h]
  · linarith [half_sq q.2.1, sq_nonneg ((q.2.2 : ℝ) + th q.1 1)]
  · linarith [half_sq q.2.2, sq_nonneg ((q.2.1 : ℝ) + th q.1 0)]

theorem sq_half (q : QQm) : 1 / 2 ≤ √(qs q) := Real.le_sqrt_of_sq_le (by have := qs_ge q; norm_num; linarith)

/-- Lattice squared momentum. -/
noncomputable def lm (n : ℕ) (q : QQm) : ℝ := 4 * Real.sin (Real.pi * (q.2.1 + th q.1 0) / n) ^ 2 + 4 * Real.sin (Real.pi * (q.2.2 + th q.1 1) / n) ^ 2

/-- Lattice frequency. -/
noncomputable def lo (n : ℕ) (q : QQm) : ℝ := 2 * Real.arsinh (√(lm n q) / 2)

theorem ze_int (n : ℕ) [NeZero n] (θ : ℝ) (i : ℤ) : ‖1 - ze n θ (i : ZMod n)‖ ^ 2 = 4 * Real.sin (Real.pi * (i + θ) / n) ^ 2 := by
  have n0 : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  obtain ⟨m, hm⟩ : ∃ m : ℤ, i = ((i : ZMod n).val : ℤ) + n * m := by
    have : (((i : ZMod n).val : ℤ) : ZMod n) = (i : ZMod n) := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at this
    obtain ⟨m, h⟩ := this
    exact ⟨m, by linarith⟩
  have e : ze n θ (i : ZMod n) = Complex.exp (Complex.I * ((2 * (Real.pi * (i + θ) / n) : ℝ) : ℂ)) := by
    have hc : (i : ℂ) = ((i : ZMod n).val : ℂ) + n * m := by exact_mod_cast congrArg (fun z : ℤ => (z : ℂ)) hm
    unfold ze
    rw [← mul_one (Complex.exp _), ← Complex.exp_int_mul_two_pi_mul_I m, ← Complex.exp_add]
    congr 1
    push_cast; rw [hc]; field_simp; ring
  rw [e, norm_sub_rev, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, sq_abs, mul_div_cancel_left₀ _ (two_ne_zero)]
  ring

theorem om_lo (n : ℕ) [NeZero n] (c : Fin 3) (i j : ℤ) : om c ((i : ZMod n), (j : ZMod n)) = lo n (c, i, j) := by
  unfold om lo ms lm
  rw [ze_int, ze_int]

theorem sin_low {a : ℝ} (h : |a| ≤ 2 * Real.pi / 3) : a ^ 2 / Real.pi ^ 2 ≤ Real.sin a ^ 2 := by
  have p := Real.pi_pos
  have key : ∀ b, 0 ≤ b → b ≤ 2 * Real.pi / 3 → b / Real.pi ≤ Real.sin b := fun b b0 hb => by
    have s := Real.mul_le_sin (x := b / 2) (by linarith) (by linarith)
    have c : 1 / 2 ≤ Real.cos (b / 2) := by
      rw [← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    have e : Real.sin b = 2 * Real.sin (b / 2) * Real.cos (b / 2) := by rw [← Real.sin_two_mul]; congr 1; ring
    have e2 : 2 / Real.pi * (b / 2) = b / Real.pi := by field_simp
    rw [e2] at s
    have b1 : 0 ≤ b / Real.pi := by positivity
    rw [e]; nlinarith
  have k := key |a| (abs_nonneg a) h
  have k2 := pow_le_pow_left₀ (by positivity) k 2
  rw [div_pow, sq_abs] at k2
  refine k2.trans (le_of_eq ?_)
  rcases abs_choice a with q | q <;> rw [q]
  rw [Real.sin_neg, neg_sq]

theorem arsinh_low {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ 3 / 2) : x / 2 ≤ Real.arsinh x := by
  rw [← Real.sinh_le_sinh, Real.sinh_arsinh, Real.sinh_eq]
  have a := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := x / 2) (by rw [abs_of_nonneg (by linarith)]; linarith))).2
  have b := Real.add_one_le_exp (-(x / 2))
  nlinarith

/-- Uniform lower bound for lattice frequencies. -/
theorem lo_low {n : ℕ} (n3 : 3 ≤ n) (q : QQm) (h1 : |(q.2.1 : ℝ)| ≤ n / 2) (h2 : |(q.2.2 : ℝ)| ≤ n / 2) : √(qs q) / n ≤ lo n q := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have n3' : (3 : ℝ) ≤ n := by exact_mod_cast n3
  have p := Real.pi_pos
  have ang : ∀ (i : ℤ) (θ : ℝ), |(i : ℝ)| ≤ n / 2 → (θ = 0 ∨ θ = 1 / 2) → ((i : ℝ) + θ) ^ 2 / n ^ 2 ≤ Real.sin (Real.pi * (i + θ) / n) ^ 2 := fun i θ hi ht => by
    have t1 : |θ| ≤ 1 / 2 := by rcases ht with q | q <;> rw [q] <;> norm_num
    have a : |(i : ℝ) + θ| ≤ 2 / 3 * n := (abs_add_le _ _).trans (by linarith)
    have := sin_low (a := Real.pi * (i + θ) / n) (by
      rw [abs_div, abs_mul, abs_of_pos p, abs_of_pos n0, div_le_iff₀ n0]; nlinarith)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have l1 := ang q.2.1 (th q.1 0) h1 (th_or _ _)
  have l2 := ang q.2.2 (th q.1 1) h2 (th_or _ _)
  have m1 : 4 * (qs q / n ^ 2) ≤ lm n q := by unfold qs lm; rw [add_div]; linarith
  have m2 : lm n q ≤ 9 := by
    unfold lm; linarith [Real.sin_sq_le_one (Real.pi * (q.2.1 + th q.1 0) / n), Real.sin_sq_le_one (Real.pi * (q.2.2 + th q.1 1) / n)]
  have s1 : 2 * (√(qs q) / n) ≤ √(lm n q) := by
    refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq ?_) m1)
    rw [mul_pow, div_pow, Real.sq_sqrt (by linarith [qs_ge q])]; norm_num
  have s2 : √(lm n q) ≤ 3 := Real.sqrt_le_iff.2 ⟨by norm_num, m2.trans (by norm_num)⟩
  have := arsinh_low (x := √(lm n q) / 2) (by positivity) (by linarith)
  unfold lo; linarith

theorem sin_tendsto (a : ℝ) : Tendsto (fun n : ℕ => (n : ℝ) * Real.sin (a / n)) atTop (nhds a) := by
  have h : HasDerivAt (fun x : ℝ => Real.sin (a * x)) a 0 := by
    have := (Real.hasDerivAt_sin (a * 0)).comp 0 ((hasDerivAt_id (0 : ℝ)).const_mul a)
    simpa [Function.comp_def] using this
  have t := h.tendsto_slope_zero_right
  have u : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (nhdsWithin 0 (Set.Ioi 0)) := tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  refine (t.comp u).congr fun n => ?_
  simp [div_eq_mul_inv]

theorem arsinh_tendsto {x : ℕ → ℝ} {a : ℝ} (h : Tendsto (fun n : ℕ => (n : ℝ) * x n) atTop (nhds a)) (x0 : ∀ n, 0 ≤ x n) :
    Tendsto (fun n : ℕ => (n : ℝ) * Real.arsinh (x n)) atTop (nhds a) := by
  have up : ∀ n : ℕ, (n : ℝ) * Real.arsinh (x n) ≤ n * x n := fun n => mul_le_mul_of_nonneg_left (arsinh_le (x0 n)) (Nat.cast_nonneg n)
  have xz : Tendsto x atTop (nhds 0) := by
    have i : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have := i.mul h
    rw [zero_mul] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  have lo : ∀ᶠ n : ℕ in atTop, (n : ℝ) * x n - (n * x n) * x n ≤ n * Real.arsinh (x n) := by
    filter_upwards [xz.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with n hn
    have y0 : 0 ≤ x n - x n ^ 2 := by nlinarith [x0 n]
    have : x n - x n ^ 2 ≤ Real.arsinh (x n) := by
      rw [← Real.sinh_le_sinh, Real.sinh_arsinh, Real.sinh_eq]
      have a := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := x n - x n ^ 2) (by rw [abs_of_nonneg y0]; nlinarith [x0 n]))).2
      have b := Real.add_one_le_exp (-(x n - x n ^ 2))
      have c : (x n - x n ^ 2) ^ 2 ≤ x n ^ 2 := pow_le_pow_left₀ y0 (by nlinarith [x0 n]) 2
      linarith [sq_nonneg (x n)]
    calc _ = n * (x n - x n ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg n)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ h lo (Eventually.of_forall up)
  simpa using h.sub (h.mul xz)

/-- Lattice frequencies converge to the levels. -/
theorem lo_tendsto (q : QQm) : Tendsto (fun n : ℕ => (n : ℝ) * lo n q) atTop (nhds (en q)) := by
  have a := sin_tendsto (Real.pi * (q.2.1 + th q.1 0))
  have b := sin_tendsto (Real.pi * (q.2.2 + th q.1 1))
  have m : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * lm n q) atTop (nhds ((2 * Real.pi) ^ 2 * qs q)) := by
    have := ((a.pow 2).const_mul 4).add ((b.pow 2).const_mul 4)
    refine (this.congr fun n => ?_).trans (le_of_eq ?_)
    · unfold lm; ring
    · congr 1; unfold qs; ring
  have s := m.sqrt
  have e : √((2 * Real.pi) ^ 2 * qs q) = en q := by unfold en; rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by have := Real.pi_pos; positivity)]
  rw [e] at s
  have s' : Tendsto (fun n : ℕ => (n : ℝ) * (√(lm n q) / 2)) atTop (nhds (en q / 2)) := by
    refine (s.div_const 2).congr fun n => ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (Nat.cast_nonneg n)]; ring
  have := (arsinh_tendsto s' fun n => by positivity).const_mul 2
  refine (this.congr fun n => ?_).trans (le_of_eq ?_)
  · unfold lo; ring
  · congr 1; ring

/-- Momenta represented on the lattice of side `n`. -/
def ins (n : ℕ) (q : QQm) : Prop := (-(n : ℤ) < q.2.1 * 2 ∧ q.2.1 * 2 ≤ n) ∧ -(n : ℤ) < q.2.2 * 2 ∧ q.2.2 * 2 ≤ n

open Classical in
/-- Boltzmann factors of the modes. -/
noncomputable def xX (n t : ℕ) (q : QQm) : ℝ := if ins n q then Real.exp (-(lo n q * t)) else 0

theorem xX_nonneg (n t : ℕ) (q : QQm) : 0 ≤ xX n t q := by unfold xX; split_ifs; exacts [(Real.exp_pos _).le, le_rfl]

/-- Embedding of the lattice modes. -/
def jn (n : ℕ) (p : Fin 3 × ZMod n × ZMod n) : QQm := (p.1, p.2.1.valMinAbs, p.2.2.valMinAbs)

theorem ZF_tsum (n t : ℕ) [NeZero n] [NeZero t] : ZF n t = ∑' a, fw (xX n t) a := by
  have t0 : (0 : ℝ) < t := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne t)
  have mi : ∀ p, ins n (jn n p) := fun p => ⟨ZMod.valMinAbs_mem_Ioc p.2.1, ZMod.valMinAbs_mem_Ioc p.2.2⟩
  have lj : ∀ p : Fin 3 × ZMod n × ZMod n, lo n (jn n p) = om p.1 p.2 := fun p => by
    unfold jn; rw [← om_lo, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs]
  have ij : Function.Injective (jn n) := fun p p' h => by
    have h1 := congrArg (fun q : QQm => q.1) h
    have h2 := ZMod.injective_valMinAbs (congrArg (fun q : QQm => q.2.1) h)
    have h3 := ZMod.injective_valMinAbs (congrArg (fun q : QQm => q.2.2) h)
    exact Prod.ext h1 (Prod.ext h2 h3)
  have su : ∀ q, ins n q → ∃ p, jn n p = q := fun q h => by
    refine ⟨(q.1, (q.2.1 : ZMod n), (q.2.2 : ZMod n)), ?_⟩
    have a := (ZMod.valMinAbs_spec (q.2.1 : ZMod n) q.2.1).2 ⟨rfl, h.1⟩
    have b := (ZMod.valMinAbs_spec (q.2.2 : ZMod n) q.2.2).2 ⟨rfl, h.2⟩
    unfold jn; rw [a, b]
  have l1 : ∀ q, xX n t q < 1 := fun q => by
    unfold xX; split_ifs with h
    · obtain ⟨p, rfl⟩ := su q h
      rw [lj]; exact Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos (om_pos _ _) t0))
    · exact one_pos
  have H := fock_hasSum (xX_nonneg n t) l1 (s := univ.image (jn n)) fun q hq => by
    unfold xX; rw [if_neg fun h => hq ?_]
    obtain ⟨p, hp⟩ := su q h; exact mem_image.2 ⟨p, mem_univ _, hp⟩
  rw [H.tsum_eq, prod_image fun _ _ _ _ h => ij h, Fintype.prod_prod_type]
  unfold ZF
  refine prod_congr rfl fun c _ => prod_congr rfl fun p _ => ?_
  have : xX n t (jn n (c, p)) = Real.exp (-(om c p * t)) := by unfold xX; rw [if_pos (mi _), lj]
  rw [this]

/-- Majorant of the Boltzmann factors. -/
noncomputable def yY (q : QQm) : ℝ := Real.exp (-√(qs q))

theorem geo_int : Summable fun i : ℤ => Real.exp (-(|(i : ℝ)| / 2)) := by
  have g : Summable fun k : ℕ => Real.exp (-((k : ℝ) / 2)) := by
    have := summable_geometric_of_lt_one (Real.exp_pos (-(1 / 2 : ℝ))).le (Real.exp_lt_one_iff.2 (by norm_num))
    refine this.congr fun k => ?_
    rw [← Real.exp_nat_mul]; congr 1; ring
  refine Summable.of_nat_of_neg (g.congr fun k => ?_) (g.congr fun k => ?_)
  · simp
  · simp

theorem yY_summable : Summable yY := by
  have h : Summable fun p : ℤ × ℤ => Real.exp (-(|(p.1 : ℝ)| / 2)) * Real.exp (-(|(p.2 : ℝ)| / 2)) :=
    geo_int.mul_of_nonneg geo_int (fun _ => (Real.exp_pos _).le) fun _ => (Real.exp_pos _).le
  have b : ∀ q : QQm, yY q ≤ Real.exp (1 / 2) * (Real.exp (-(|(q.2.1 : ℝ)| / 2)) * Real.exp (-(|(q.2.2 : ℝ)| / 2))) := fun q => by
    unfold yY
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have t : ∀ (i : ℤ) (θ : ℝ), (θ = 0 ∨ θ = 1 / 2) → |(i : ℝ)| ≤ |(i : ℝ) + θ| + 1 / 2 := fun i θ ht => by
      have := abs_sub ((i : ℝ) + θ) θ
      rw [add_sub_cancel_right] at this
      have t1 : |θ| ≤ 1 / 2 := by rcases ht with q | q <;> rw [q] <;> norm_num
      linarith
    have a := t q.2.1 _ (th_or q.1 0)
    have b := t q.2.2 _ (th_or q.1 1)
    have c : (|(q.2.1 : ℝ) + th q.1 0| + |(q.2.2 : ℝ) + th q.1 1|) / 2 ≤ √(qs q) := by
      refine Real.le_sqrt_of_sq_le ?_
      unfold qs
      rw [← sq_abs ((q.2.1 : ℝ) + th q.1 0), ← sq_abs ((q.2.2 : ℝ) + th q.1 1)]
      nlinarith [sq_nonneg (|(q.2.1 : ℝ) + th q.1 0| - |(q.2.2 : ℝ) + th q.1 1|)]
    linarith
  refine Summable.of_nonneg_of_le (fun q => (Real.exp_pos _).le) b (Summable.mul_left _ ?_)
  have f : Summable fun c : Fin 3 => (1 : ℝ) := (hasSum_fintype _).summable
  have := f.mul_of_nonneg h (fun _ => zero_le_one) fun _ => by positivity
  simpa only [one_mul] using this

theorem yY_le (q : QQm) : yY q ≤ Real.exp (-(1 / 2)) := Real.exp_le_exp.2 (by linarith [sq_half q])

/-- Free levels: the total energy of an occupation number. -/
noncomputable def Ea (a : QQm →₀ ℕ) : ℝ := a.sum fun q m => m * en q

theorem en_ge (q : QQm) : Real.pi ≤ en q := by unfold en; nlinarith [sq_half q, Real.pi_pos]

theorem fw_Ea (κ : ℝ) (a : QQm →₀ ℕ) : fw (fun q => Real.exp (-(κ * en q))) a = Real.exp (-(κ * Ea a)) := by
  unfold fw Ea Finsupp.prod Finsupp.sum
  rw [mul_sum, ← sum_neg_distrib, Real.exp_sum]
  exact prod_congr rfl fun q _ => by dsimp only; rw [← Real.exp_nat_mul]; congr 1; ring

/-- The lattice factors are dominated. -/
theorem xX_le {n t : ℕ} (n3 : 3 ≤ n) (h : n ≤ t) (q : QQm) : xX n t q ≤ yY q := by
  unfold xX; split_ifs with i
  · have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have ht : (n : ℝ) ≤ t := by exact_mod_cast h
    have ab : ∀ i : ℤ, (-(n : ℤ) < i * 2 ∧ i * 2 ≤ n) → |(i : ℝ)| ≤ n / 2 := fun i hi => by
      have a : (-(n : ℝ)) < i * 2 := by exact_mod_cast hi.1
      have b : (i : ℝ) * 2 ≤ n := by exact_mod_cast hi.2
      rw [abs_le]; constructor <;> linarith
    have l := lo_low n3 q (ab _ i.1) (ab _ i.2)
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    calc √(qs q) = √(qs q) / n * n := by field_simp
      _ ≤ lo n q * t := mul_le_mul l ht n0.le ((by positivity : 0 ≤ √(qs q) / n).trans l)
  · exact (Real.exp_pos _).le

/-- **Limit of the free partition function.** -/
theorem free_limit (T : ℕ → ℕ) (hT : ∀ n, n ≤ T n) {κ : ℝ} (hκ : Tendsto (fun n : ℕ => (T n : ℝ) / n) atTop (nhds κ)) :
    Tendsto (fun n : ℕ => ∑' a, fw (xX n (T n)) a) atTop (nhds (∑' a, Real.exp (-(κ * Ea a)))) := by
  simp only [← fw_Ea]
  refine fock_tendsto (Y := yY) ?_ (Real.exp_lt_one_iff.2 (by norm_num : -(1 / 2 : ℝ) < 0)) (fun q => (Real.exp_pos _).le) yY_le yY_summable fun q => ?_
  · filter_upwards [eventually_ge_atTop 3] with n hn q
    exact ⟨xX_nonneg _ _ _, xX_le hn (hT n) q⟩
  · have a := (hκ.mul (lo_tendsto q)).neg.rexp
    refine a.congr' ?_
    filter_upwards [eventually_ge_atTop (2 * (q.2.1.natAbs + q.2.2.natAbs) + 1)] with n hn
    have n0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have : ins n q := by unfold ins; omega
    unfold xX; rw [if_pos this]
    congr 2; field_simp

theorem Ea_summable {κ : ℝ} (hκ : 1 ≤ κ) : Summable fun a => Real.exp (-(κ * Ea a)) := by
  simp only [← fw_Ea]
  have p := Real.pi_pos
  have b : ∀ q, Real.exp (-(κ * en q)) ≤ yY q := fun q => by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have e0 : 0 ≤ en q := p.le.trans (en_ge q)
    have : √(qs q) ≤ en q := by unfold en; nlinarith [Real.sqrt_nonneg (qs q), Real.two_le_pi]
    nlinarith
  exact fock_summable (fun q => (Real.exp_pos _).le) (Real.exp_lt_one_iff.2 (by norm_num : -(1 / 2 : ℝ) < 0)) (fun q => (b q).trans (yY_le q))
    (Summable.of_nonneg_of_le (fun q => (Real.exp_pos _).le) b yY_summable)

end P4.Tor
