import P4Uniform.ZSlice
import P4Uniform.ZTim
import P4Uniform.ZInt
import P4Uniform.Normalizer
import P4Uniform.Wilson

/-!
# The tail at large action
-/

open Quaternion Finset MeasureTheory ENNReal
set_option linter.unusedSectionVars false

namespace P4.Tor
variable {n t : ℕ} [NeZero n] [NeZero t]
variable (ν : Measure SU2) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

/-- One link weight. -/
noncomputable def wc (β : ℝ) : ℝ≥0∞ := ∫⁻ u, ENNReal.ofReal (Real.exp (-(β / 2 * ‖(1 : ℍ[ℝ]) - u‖ ^ 2))) ∂ν

theorem wc_cb {β : ℝ} (hβ : 0 < β) : wc ν β = ENNReal.ofReal (cb (√β)⁻¹) := by
  rw [cb_eq_haar ν (inv_pos.2 (Real.sqrt_pos.2 hβ))]
  refine lintegral_congr fun u => ?_
  unfold lw
  rw [norm_sub_rev, dist_one, vS, inv_pow, Real.sq_sqrt hβ.le]
  congr 3; rw [div_inv_eq_mul]; ring

theorem wc_le : ∃ C : ℝ, 1 ≤ C ∧ ∀ β : ℝ, 1 ≤ β → wc ν β ≤ ENNReal.ofReal (C * (√β)⁻¹ ^ 3) := by
  obtain ⟨K, K0, h⟩ := Zg_bound
  have p0 : 0 ≤ √(2 * Real.pi) ^ 3 := by positivity
  refine ⟨1 + √(2 * Real.pi) ^ 3 + K, by linarith, fun β hβ => ?_⟩
  have s1 : 1 ≤ √β := Real.one_le_sqrt.2 hβ
  have g0 : 0 < (√β)⁻¹ := by positivity
  have g1 : (√β)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ s1
  rw [wc_cb ν (by linarith)]
  refine ENNReal.ofReal_le_ofReal ?_
  have b := (abs_le.1 (h _ g0)).2
  have b2 : Zg (√β)⁻¹ ≤ 1 + √(2 * Real.pi) ^ 3 + K := by
    have := mul_le_mul_of_nonneg_left (pow_le_one₀ g0.le g1 (n := 2)) K0
    linarith
  have j : jg (√β)⁻¹ ≤ (√β)⁻¹ ^ 3 := by
    unfold jg
    refine div_le_self (by positivity) ?_
    have := Real.two_le_pi; nlinarith
  have j0 : 0 ≤ jg (√β)⁻¹ := by unfold jg; positivity
  have S : 0 ≤ 1 + √(2 * Real.pi) ^ 3 + K := by positivity
  unfold cb
  calc jg (√β)⁻¹ * Zg (√β)⁻¹ ≤ jg (√β)⁻¹ * (1 + √(2 * Real.pi) ^ 3 + K) := mul_le_mul_of_nonneg_left b2 j0
    _ ≤ (√β)⁻¹ ^ 3 * (1 + √(2 * Real.pi) ^ 3 + K) := mul_le_mul_of_nonneg_right j S
    _ = _ := mul_comm _ _

theorem link_int (β : ℝ) (v g g' : SU2) : ∫⁻ u : SU2, ENNReal.ofReal (Real.exp (-(β / 2 * ‖(v : ℍ[ℝ]) * g' - g * u‖ ^ 2))) ∂ν = wc ν β := by
  rw [← lintegral_mul_left_eq_self (μ := ν) _ (g⁻¹ * v * g')]
  refine lintegral_congr fun u => ?_
  have e : (v : ℍ[ℝ]) * g' - g * ((g⁻¹ * v * g' * u : SU2) : ℍ[ℝ]) = (v : ℍ[ℝ]) * g' * (1 - u) := by
    have : (g : ℍ[ℝ]) * ((g⁻¹ * v * g' * u : SU2) : ℍ[ℝ]) = v * g' * u := by
      rw [← Metric.unitSphere.coe_mul, ← Metric.unitSphere.coe_mul, ← Metric.unitSphere.coe_mul]
      congr 1; group
    rw [this, mul_sub, mul_one]
  rw [e, norm_mul, norm_mul, su_norm, su_norm, one_mul, one_mul]

theorem sA_nonneg (V : SL n) : 0 ≤ sA V := sum_nonneg fun _ _ => sq_nonneg _
theorem tA_nonneg (V V' : SL n) (g : SG n) : 0 ≤ tA V g V' := sum_nonneg fun _ _ => sq_nonneg _

theorem ti_le_one {β : ℝ} (hβ : 0 ≤ β) (V V' : SL n) (g : SG n) : ti β V V' g ≤ 1 := by
  unfold ti
  have := sA_nonneg V; have := sA_nonneg V'; have := tA_nonneg V V' g
  exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))

theorem tk_le_one {β : ℝ} (hβ : 0 ≤ β) (V V' : SL n) : tk ν β V V' ≤ 1 := by
  refine (integral_mono (ti_int ν β V V') (integrable_const (1 : ℝ)) fun g => ti_le_one hβ V V' g).trans ?_
  simp

/-- Row bound of the transfer kernel. -/
theorem row_bound {β : ℝ} (hβ : 0 ≤ β) (V : SL n) : ∫⁻ V', ENNReal.ofReal (tk ν β V V') ∂hp ν (Fin 2 × Sx n) ≤ wc ν β ^ (2 * (n * n)) := by
  simp only [ofReal_tk]
  have m := ti_meas (Y := SL n × SG n) (n := n) β (fun _ => V) (fun p => p.1) (fun p => p.2) measurable_const measurable_fst measurable_snd
  have sw := lintegral_lintegral_swap (μ := hp ν (Fin 2 × Sx n)) (ν := hp ν (Sx n)) (f := fun V' g => ENNReal.ofReal (ti β V V' g)) m.aemeasurable
  rw [sw]
  have b : ∀ g : SG n, ∫⁻ V', ENNReal.ofReal (ti β V V' g) ∂hp ν (Fin 2 × Sx n) ≤ wc ν β ^ (2 * (n * n)) := fun g => by
    have c : ∀ V' : SL n, ENNReal.ofReal (ti β V V' g) ≤ ∏ e, ENNReal.ofReal (Real.exp (-(β / 2 * ‖(V e : ℍ[ℝ]) * g (e.2 + e2 e.1) - g e.2 * V' e‖ ^ 2))) := fun V' => by
      rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      rw [sum_neg_distrib, ← mul_sum]
      change _ ≤ -(β / 2 * tA V g V')
      have h1 : 0 ≤ β / 4 * sA V := mul_nonneg (by positivity) (sA_nonneg V)
      have h2 : 0 ≤ β / 4 * sA V' := mul_nonneg (by positivity) (sA_nonneg V')
      linarith
    refine (lintegral_mono c).trans ?_
    have mm : ∀ e : Fin 2 × Sx n, Measurable fun u : SU2 => ENNReal.ofReal (Real.exp (-(β / 2 * ‖(V e : ℍ[ℝ]) * g (e.2 + e2 e.1) - g e.2 * u‖ ^ 2))) := fun e => by
      have : Continuous fun u : SU2 => Real.exp (-(β / 2 * ‖(V e : ℍ[ℝ]) * g (e.2 + e2 e.1) - g e.2 * u‖ ^ 2)) :=
        (continuous_const.mul ((continuous_const.sub (continuous_const.mul continuous_subtype_val)).norm.pow 2)).neg.rexp
      exact this.measurable.ennreal_ofReal
    have := lintegral_pi_prod ν (f := fun e u => ENNReal.ofReal (Real.exp (-(β / 2 * ‖(V e : ℍ[ℝ]) * g (e.2 + e2 e.1) - g e.2 * u‖ ^ 2)))) mm
    refine (le_of_eq this).trans ?_
    simp only [link_int]
    rw [prod_const, card_univ, Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_fin]
  refine (lintegral_mono b).trans ?_
  simp

/-- **Crude bound of the partition function.** -/
theorem Zp_le {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) : Zp ν n (m + 2) β ≤ (wc ν β ^ (2 * (n * n))) ^ (m + 1) := by
  rw [Zp_chain]
  have h := closed_chain (hp ν (Fin 2 × Sx n)) (TK ν β) m
  have h2 := closed_le (hp ν (Fin 2 × Sx n)) (TK ν β) (row_bound ν hβ) (tk_le_one ν hβ) m
  exact (le_of_eq h).trans h2

/-- Splitting off the tail. -/
theorem Zp_split {β ε : ℝ} (hβ : 0 ≤ β) : Zp ν n t β ≤ ∫⁻ U, Fs β ε U ∂hp ν (Lk n t) + ENNReal.ofReal (Real.exp (-(β * ε / 2))) * Zp ν n t (β / 2) := by
  unfold Zp
  have mE : Measurable fun U : Lk n t → SU2 => ENNReal.ofReal (Real.exp (-(β / 2 * St fun i x => U (i, x)))) :=
    (continuous_const.mul continuous_St).neg.rexp.measurable.ennreal_ofReal
  rw [← lintegral_const_mul _ mE, ← lintegral_add_left (measurable_Fs β ε)]
  refine lintegral_mono fun U => ?_
  unfold Fs
  by_cases h : St (fun i x => U (i, x)) ≤ ε
  · rw [Set.indicator_of_mem (by exact h)]; exact le_self_add
  · rw [Set.indicator_of_notMem (by exact h), zero_add, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have := mul_le_mul_of_nonneg_left (not_le.1 h).le hβ
    linarith

theorem Fs_le_Zp (β ε : ℝ) : ∫⁻ U, Fs β ε U ∂hp ν (Lk n t) ≤ Zp ν n t β :=
  lintegral_mono fun _ => Set.indicator_le_self _ _ _

theorem ms_le (c : Fin 3) (p : ZMod n × ZMod n) : ms c p ≤ 9 := by
  have h : ∀ θ (k : ZMod n), ‖1 - ze n θ k‖ ^ 2 ≤ 4 := fun θ k => by
    have := norm_sub_le (1 : ℂ) (ze n θ k)
    rw [norm_one, ze_norm] at this
    nlinarith [norm_nonneg (1 - ze n θ k)]
  unfold ms; linarith [h (th c 0) p.1, h (th c 1) p.2]

theorem arsinh_le {x : ℝ} (hx : 0 ≤ x) : Real.arsinh x ≤ x := by
  rw [← Real.sinh_le_sinh, Real.sinh_arsinh]; exact Real.self_le_sinh_iff.2 hx

theorem om_le (c : Fin 3) (p : ZMod n × ZMod n) : om c p ≤ √(ms c p) := by
  have := arsinh_le (x := √(ms c p) / 2) (by positivity)
  unfold om; linarith

theorem zp_ge : Real.exp (-5) ^ (n * n) ≤ zp n := by
  have h : ∀ (c : Fin 3) (p : ZMod n × ZMod n), Real.exp (-3 / 2) ≤ Real.exp (-(om c p / 2)) := fun c p => by
    have a : √(ms c p) ≤ 3 := Real.sqrt_le_iff.2 ⟨by norm_num, (ms_le c p).trans (by norm_num)⟩
    refine Real.exp_le_exp.2 ?_
    linarith [om_le c p]
  have : ∏ c : Fin 3, ∏ p : ZMod n × ZMod n, Real.exp (-3 / 2) ≤ zp n :=
    prod_le_prod (fun _ _ => by positivity) fun c _ => prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun p _ => h c p
  refine le_trans ?_ this
  simp only [prod_const, card_univ, Fintype.card_prod, ZMod.card, Fintype.card_fin]
  rw [← pow_mul, mul_comm (n * n) 3, pow_mul (Real.exp (-3 / 2)) 3 (n * n)]
  refine pow_le_pow_left₀ (Real.exp_pos (-5)).le ?_ (n * n)
  rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by norm_num)

theorem L0_ge : ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) [NeZero n] (β : ℝ), 0 < β → (c / β ^ 3) ^ (n * n) ≤ L0 n β := by
  refine ⟨jg 1 ^ 2 * (2 * Real.pi) ^ 3 * Real.exp (-5), by have := Tor.jg_pos; positivity, fun n _ β hβ => ?_⟩
  unfold L0
  have : √(2 * Real.pi / β) ^ 6 = (2 * Real.pi) ^ 3 / β ^ 3 := by
    rw [show 6 = 2 * 3 by norm_num, pow_mul, Real.sq_sqrt (by positivity), div_pow]
  rw [this, show jg 1 ^ 2 * (2 * Real.pi) ^ 3 * Real.exp (-5) / β ^ 3 = (jg 1 ^ 2 * ((2 * Real.pi) ^ 3 / β ^ 3)) * Real.exp (-5) by ring, mul_pow]
  exact mul_le_mul_of_nonneg_left zp_ge (by have := Tor.jg_pos; positivity)

/-- The tail is negligible. -/
theorem tail_real {n t : ℕ} {M A β C c L : ℝ} (hn : (n : ℝ) ≤ M) (ht : ((t : ℕ) : ℝ) ≤ M) (M1 : 1 ≤ M) (β1 : 1 ≤ β) (hl : Real.log β ≤ M)
    (C1 : 1 ≤ C) (c0 : 0 < c) (hA : 2 * (4 + Real.log (8 * C ^ 2) + |Real.log c|) ≤ A) (hL : (c / β ^ 3) ^ (n * n) ≤ L) (t1 : 1 ≤ t) :
    Real.exp (-(β * (A * M ^ 3 / β) / 2)) * ((C * (√(β / 2))⁻¹ ^ 3) ^ (2 * (n * n))) ^ (t - 1) ≤ L ^ t / M := by
  have M0 : 0 < M := by linarith
  have b0 : 0 < β := by linarith
  have M3 : M ≤ M ^ 3 := le_self_pow₀ M1 (by norm_num)
  have x0 : 0 ≤ Real.log (8 * C ^ 2) := Real.log_nonneg (by nlinarith)
  have n2 : ((n * n : ℕ) : ℝ) ≤ M ^ 2 := by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have nt : ((n * n * t : ℕ) : ℝ) ≤ M ^ 3 := by
    rw [Nat.cast_mul]; calc _ ≤ M ^ 2 * M := mul_le_mul n2 ht (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  have e1 : (C * (√(β / 2))⁻¹ ^ 3) ^ (2 * (n * n)) = (8 * C ^ 2 / β ^ 3) ^ (n * n) := by
    rw [pow_mul]; congr 1
    rw [mul_pow, ← pow_mul, mul_comm 3 2, pow_mul, inv_pow, Real.sq_sqrt (by positivity)]; field_simp; norm_num
  have e2 : β * (A * M ^ 3 / β) / 2 = A * M ^ 3 / 2 := by field_simp
  rw [e1, e2, le_div_iff₀ M0]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hL t)
  have l1 : (8 * C ^ 2 / β ^ 3) ^ (n * n) = Real.exp ((n * n : ℕ) * (Real.log (8 * C ^ 2) - 3 * Real.log β)) := by
    rw [Real.exp_nat_mul, Real.exp_sub, Real.exp_log (by positivity), show (3 : ℝ) * Real.log β = (3 : ℕ) * Real.log β by norm_num, Real.exp_nat_mul, Real.exp_log b0]
  have l2 : (c / β ^ 3) ^ (n * n) = Real.exp ((n * n : ℕ) * (Real.log c - 3 * Real.log β)) := by
    rw [Real.exp_nat_mul, Real.exp_sub, Real.exp_log c0, show (3 : ℝ) * Real.log β = (3 : ℕ) * Real.log β by norm_num, Real.exp_nat_mul, Real.exp_log b0]
  have l3 : M ≤ Real.exp (M ^ 3) := by linarith [Real.add_one_le_exp (M ^ 3)]
  rw [l1, l2, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  refine (mul_le_mul_of_nonneg_left l3 (by positivity)).trans ?_
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have q1 : ((n * n * s : ℕ) : ℝ) ≤ M ^ 3 := le_trans (by exact_mod_cast Nat.mul_le_mul_left _ (Nat.le_succ s)) nt
  have k1 : ((n * n * s : ℕ) : ℝ) * Real.log (8 * C ^ 2) ≤ M ^ 3 * Real.log (8 * C ^ 2) := mul_le_mul_of_nonneg_right q1 x0
  have k2 : -(((n * n * (s + 1) : ℕ) : ℝ) * Real.log c) ≤ M ^ 3 * |Real.log c| := by
    have := neg_abs_le (Real.log c)
    have a : -(((n * n * (s + 1) : ℕ) : ℝ) * Real.log c) ≤ ((n * n * (s + 1) : ℕ) : ℝ) * |Real.log c| := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (n * n * (s + 1))]
    exact a.trans (mul_le_mul_of_nonneg_right nt (abs_nonneg _))
  have k3 : ((n * n : ℕ) : ℝ) * Real.log β ≤ M ^ 3 := by
    calc _ ≤ M ^ 2 * M := mul_le_mul n2 hl (Real.log_nonneg β1) (by positivity)
      _ = _ := by ring
  have k4 := mul_le_mul_of_nonneg_right hA (show 0 ≤ M ^ 3 by positivity)
  push_cast at *
  linarith

end P4.Tor
