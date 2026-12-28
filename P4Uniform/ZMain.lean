import P4Uniform.ZTail
import P4Uniform.ZLow
import P4Uniform.YJoin

/-!
# The partition function, uniformly for `β ≥ C n⁵`
-/

open Quaternion Finset MeasureTheory ENNReal
set_option linter.unusedSectionVars false

namespace P4.Tor
variable {n t : ℕ} [NeZero n] [NeZero t]

theorem St_gU (h : Tx n t → SU2) (U : Lk n t → SU2) : St (fun i x => gU h U (i, x)) = St (fun i x => U (i, x)) := St_ga h fun i x => U (i, x)

theorem St_nonneg (U : Fin 3 → Tx n t → SU2) : 0 ≤ St U := by unfold St; positivity

theorem Fd_fl (U : Lk n t → SU2) (i j : Fin 3) (hi : i ≠ 2) (hj : j = 2 ∨ j ≠ 2) (x : Tx n t) (h : zz (-1) j (x + es i) = zz (-1) j x) :
    ‖Fd (fun i x => fl U (i, x)) i j x‖ = ‖Fd (fun i x => U (i, x)) i j x‖ := by
  have o : ∀ y : Tx n t, zz (-1) i y = 1 := fun y => by unfold zz; rw [if_neg fun q => hi q.1]
  have e : Fd (fun i x => fl U (i, x)) i j x = (zz (-1) j x) • Fd (fun i x => U (i, x)) i j x := by
    unfold Fd
    simp only [fl_coe, o, h, Quaternion.coe_one, one_mul, Quaternion.coe_mul_eq_smul, mul_smul_comm, smul_mul_assoc, smul_sub]
  rw [e, norm_smul]
  rcases zz_sq (n := n) (t := t) (r := -1) (Or.inr rfl) j x with q | q <;> rw [q] <;> simp

theorem St_fl (U : Lk n t → SU2) : St (fun i x => fl U (i, x)) = St (fun i x => U (i, x)) := by
  unfold St
  have h1 : ∀ x : Tx n t, ‖Fd (fun i x => fl U (i, x)) 0 1 x‖ = ‖Fd (fun i x => U (i, x)) 0 1 x‖ := fun x => Fd_fl U 0 1 (by decide) (by decide) x (by simp [zz])
  have h2 : ∀ x : Tx n t, ‖Fd (fun i x => fl U (i, x)) 0 2 x‖ = ‖Fd (fun i x => U (i, x)) 0 2 x‖ := fun x => Fd_fl U 0 2 (by decide) (by decide) x (by simp [zz, es])
  have h3 : ∀ x : Tx n t, ‖Fd (fun i x => fl U (i, x)) 1 2 x‖ = ‖Fd (fun i x => U (i, x)) 1 2 x‖ := fun x => Fd_fl U 1 2 (by decide) (by decide) x (by simp [zz, es])
  simp only [h1, h2, h3]

theorem om_pos (c : Fin 3) (p : ZMod n × ZMod n) : 0 < om c p := by
  have h2 := om_exp c p
  have : om c p ≠ 0 := fun h => by
    rw [h, Real.exp_zero, inv_one] at h2
    have z : ms c p = 0 := by linarith
    have z1 : ‖1 - ze n (th c 0) p.1‖ ^ 2 = 0 ∧ ‖1 - ze n (th c 1) p.2‖ ^ 2 = 0 := by
      unfold ms at z
      constructor <;> nlinarith [sq_nonneg ‖1 - ze n (th c 0) p.1‖, sq_nonneg ‖1 - ze n (th c 1) p.2‖]
    have w1 : ∀ θ (k : ZMod n), ‖1 - ze n θ k‖ ^ 2 = 0 → Complex.exp (2 * Real.pi * Complex.I * θ) = 1 := fun θ k h => by
      have : ze n θ k = 1 := (sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h))).symm
      rw [← ze_pow θ k, this, one_pow]
    have a := w1 _ _ z1.1
    have b := w1 _ _ z1.2
    by_cases q : c = 0
    · have e : th c 1 = 1 / 2 := by subst q; simp [th]
      rw [e, half_exp] at b; norm_num at b
    · have e : th c 0 = 1 / 2 := by simp [th, q]
      rw [e, half_exp] at a; norm_num at a
  exact lt_of_le_of_ne (om_nonneg c p) (Ne.symm this)

theorem ZF_one : 1 ≤ ZF n t := by
  unfold ZF
  have h : ∀ (c : Fin 3) (p : ZMod n × ZMod n), 1 ≤ (1 - Real.exp (-(om c p * t)))⁻¹ := fun c p => by
    have t0 : (0 : ℝ) < t := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne t)
    have : Real.exp (-(om c p * t)) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos (om_pos c p) t0))
    exact (one_le_inv₀ (by linarith)).2 (by linarith [Real.exp_pos (-(om c p * t))])
  refine Finset.prod_induction _ (fun x : ℝ => 1 ≤ x) (fun a b ha hb => by nlinarith) le_rfl fun c _ => ?_
  exact Finset.prod_induction _ (fun x : ℝ => 1 ≤ x) (fun a b ha hb => by nlinarith) le_rfl fun p _ => h c p

theorem exp_div_le {x M : ℝ} (M1 : 1 ≤ M) : Real.exp (x / M) ≤ 1 + Real.exp x / M := by
  have M0 : 0 < M := by linarith
  have i1 : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ M1
  have := convexOn_exp.2 (Set.mem_univ x) (Set.mem_univ 0) (inv_nonneg.2 M0.le) (sub_nonneg.2 i1) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at this
  rw [div_eq_inv_mul, div_eq_inv_mul]
  linarith [inv_pos.2 M0]

/-- The small action part. -/
theorem Fs_main (ν : Measure SU2) [ν.IsHaarMeasure] [IsProbabilityMeasure ν] {M A β : ℝ} (hnt : n ≤ t) (tM : (t : ℝ) ≤ M) (M1 : 1 ≤ M) (hA : 8 * KT ≤ A)
    (hβ : CI A * M ^ 5 ≤ β) :
    ENNReal.ofReal (L0 n β ^ t * ZF n t) * ENNReal.ofReal (1 - 2 / M) ≤ ∫⁻ U, Fs β (A * M ^ 3 / β) U ∂hp ν (Lk n t) ∧
      ∫⁻ U, Fs β (A * M ^ 3 / β) U ∂hp ν (Lk n t) ≤ ENNReal.ofReal (L0 n β ^ t * ZF n t) * ENNReal.ofReal (Real.exp (cN KT / M)) := by
  obtain ⟨μ, i, hμ, E⟩ := small_action_integral5 (n := n) (t := t) ν
  obtain ⟨β0, -, -, b3, -, -⟩ := small hA M1 hβ
  have hM : (n : ℝ) ≤ M := le_trans (by exact_mod_cast hnt) tM
  have K1 := KT1
  have e0 : 0 ≤ A * M ^ 3 / β := div_nonneg (mul_nonneg (by linarith) (by positivity)) β0.le
  have t2 : (t : ℝ) ^ 2 * (A * M ^ 3 / β) ≤ 1 / 10 ^ 20 := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg t) tM 2) e0).trans b3
  have G := E (A * M ^ 3 / β) (8 * (A * M ^ 3 / β)) hnt (t2.trans (by norm_num)) le_rfl (by linarith) (Fs β (A * M ^ 3 / β)) (measurable_Fs _ _)
    (fun U => by
      unfold Fs
      refine (Set.indicator_le_self _ _ _).trans ?_
      rw [ENNReal.ofReal_le_one, Real.exp_le_one_iff]
      exact neg_nonpos.2 (mul_nonneg β0.le (St_nonneg _)))
    (fun h U => by unfold Fs; simp only [Set.indicator_apply, Set.mem_setOf_eq, St_gU])
    (fun U => by unfold Fs; simp only [Set.indicator_apply, Set.mem_setOf_eq, St_fl])
    (fun U hU => by unfold Fs; exact Set.indicator_of_notMem (by exact not_le.2 hU) _)
  change _ = Ich μ β (A * M ^ 3 / β) (8 * (A * M ^ 3 / β)) at G
  have up := Ich_le hnt hM μ tM M1 hA hβ
  have lo := Ich_ge hnt hM μ tM M1 hA hβ
  rw [← G] at up lo
  have j0 := Tor.jg_pos
  have cd : ENNReal.ofReal (jg 1 ^ Fintype.card (Lk n t)) * ZW μ β = ENNReal.ofReal (jg 1 ^ Fintype.card (Tx n t)) * ENNReal.ofReal (L0 n β ^ t * ZF n t) := by
    rw [← ZW_free μ hμ β0, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← pow_add]
    congr 3
    rw [Fintype.card_prod, Fintype.card_fin]; ring
  rw [cd, mul_assoc] at up lo
  have q0 : ENNReal.ofReal (jg 1 ^ Fintype.card (Tx n t)) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  exact ⟨(ENNReal.mul_le_mul_iff_right q0 ENNReal.ofReal_ne_top).1 lo, (ENNReal.mul_le_mul_iff_right q0 ENNReal.ofReal_ne_top).1 up⟩

theorem L0_pos (n : ℕ) [NeZero n] {β : ℝ} (hβ : 0 < β) : 0 < L0 n β := by
  have := Tor.jg_pos
  unfold L0 zp
  have : 0 < ∏ c, ∏ p : ZMod n × ZMod n, Real.exp (-(om c p / 2)) := prod_pos fun _ _ => prod_pos fun _ _ => Real.exp_pos _
  positivity

/-- **The partition function**: `Z = Λ^t ∏ (1 - e^{-ω t})⁻¹ (1 + O(1/M))`. -/
theorem Zp_main (ν : Measure SU2) [ν.IsHaarMeasure] [IsProbabilityMeasure ν] : ∃ A C : ℝ, 1 ≤ C ∧ 0 ≤ CI A ∧ ∀ (n t : ℕ) [NeZero n] [NeZero t] (M β : ℝ), n ≤ t → 2 ≤ t →
    (t : ℝ) ≤ M → 1 ≤ M → 1 ≤ β → Real.log β ≤ M → CI A * M ^ 5 ≤ β →
    ENNReal.ofReal (L0 n β ^ t * ZF n t * (1 - C / M)) ≤ Zp ν n t β ∧ Zp ν n t β ≤ ENNReal.ofReal (L0 n β ^ t * ZF n t * (1 + C / M)) := by
  obtain ⟨C1, hC1, hw⟩ := wc_le ν
  obtain ⟨c, c0, hc⟩ := L0_ge
  obtain ⟨A, hA⟩ : ∃ A, A = 8 * KT + |2 * (4 + Real.log (8 * C1 ^ 2) + |Real.log c|)| := ⟨_, rfl⟩
  have A1 : 8 * KT ≤ A := by rw [hA]; linarith [abs_nonneg (2 * (4 + Real.log (8 * C1 ^ 2) + |Real.log c|))]
  have A2 : 2 * (4 + Real.log (8 * C1 ^ 2) + |Real.log c|) ≤ A := by
    rw [hA]; linarith [le_abs_self (2 * (4 + Real.log (8 * C1 ^ 2) + |Real.log c|)), KT1]
  refine ⟨A, Real.exp (cN KT) + 2, by linarith [Real.exp_pos (cN KT)], by unfold CI; positivity, fun n t _ _ M β hnt t2 tM M1 β1 hl hβ => ?_⟩
  have β0 : 0 < β := by linarith
  have M0 : 0 < M := by linarith
  have hM : (n : ℝ) ≤ M := le_trans (by exact_mod_cast hnt) tM
  obtain ⟨lo, up⟩ := Fs_main (n := n) (t := t) ν hnt tM M1 A1 hβ
  have Lp := L0_pos n β0
  have Z1 := ZF_one (n := n) (t := t)
  have LZ : 0 ≤ L0 n β ^ t * ZF n t := mul_nonneg (by positivity) (by linarith)
  constructor
  · refine le_trans ?_ (lo.trans (Fs_le_Zp ν β _))
    rw [← ENNReal.ofReal_mul LZ]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ LZ)
    have : 2 / M ≤ (Real.exp (cN KT) + 2) / M := by gcongr; linarith [Real.exp_pos (cN KT)]
    linarith
  · refine (Zp_split ν β0.le (ε := A * M ^ 3 / β)).trans ?_
    have b2 : 2 ≤ β := by
      have b := (small A1 M1 hβ).2.2.2.2.1
      have k5 : 1 ≤ KT ^ 5 * M ^ 4 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ KT1) (one_le_pow₀ M1)
      nlinarith
    have T : ENNReal.ofReal (Real.exp (-(β * (A * M ^ 3 / β) / 2))) * Zp ν n t (β / 2) ≤ ENNReal.ofReal (L0 n β ^ t / M) := by
      obtain ⟨m, rfl⟩ : ∃ m, t = m + 2 := ⟨t - 2, by omega⟩
      have h1 := tail_real hM tM M1 β1 hl hC1 c0 A2 (hc n β β0) (by omega : 1 ≤ m + 2)
      refine le_trans ?_ (ENNReal.ofReal_le_ofReal h1)
      have p0 : 0 ≤ C1 * (√(β / 2))⁻¹ ^ 3 := by positivity
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow p0]
      gcongr
      refine (Zp_le ν (by positivity) m).trans ?_
      exact pow_le_pow_left' (pow_le_pow_left' (hw _ (by linarith)) _) _
    refine (add_le_add up T).trans ?_
    rw [← ENNReal.ofReal_mul LZ, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 := mul_le_mul_of_nonneg_left (exp_div_le (x := cN KT) M1) LZ
    have e2 : L0 n β ^ t / M ≤ L0 n β ^ t * ZF n t * (1 / M) := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) Z1) (by positivity)
    have e3 : L0 n β ^ t * ZF n t * (1 + (Real.exp (cN KT) + 2) / M) = L0 n β ^ t * ZF n t * (1 + Real.exp (cN KT) / M) + L0 n β ^ t * ZF n t * (1 / M) + L0 n β ^ t * ZF n t * (1 / M) := by ring
    have e4 : 0 ≤ L0 n β ^ t * ZF n t * (1 / M) := mul_nonneg LZ (by positivity)
    linarith

end P4.Tor
