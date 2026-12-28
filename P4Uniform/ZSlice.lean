import P4Uniform.ZCyc
import P4Uniform.ZPt
import P4Uniform.Haar

/-!
# Time slices, the transfer kernel and the partition function
-/

open Quaternion Finset MeasureTheory ENNReal

namespace P4.Tor

/-- Spatial sites. -/
abbrev Sx (n : ℕ) := ZMod n × ZMod n
/-- Spatial link fields on one time slice. -/
abbrev SL (n : ℕ) := Fin 2 × Sx n → SU2
/-- Temporal links between two slices. -/
abbrev SG (n : ℕ) := Sx n → SU2

variable {n t : ℕ}

/-- Spatial steps. -/
def e2 : Fin 2 → Sx n := ![(1, 0), (0, 1)]

/-- Twist. -/
def tws (x : Sx n) : ℝ := if x.1.val + 1 = n ∧ x.2.val + 1 = n then -1 else 1

variable [NeZero n] [NeZero t]

/-- Spatial action of a slice. -/
noncomputable def sA (V : SL n) : ℝ := ∑ x : Sx n, ‖(V (0, x) : ℍ[ℝ]) * V (1, x + e2 0) - (tws x : ℍ[ℝ]) * (V (1, x) * V (0, x + e2 1))‖ ^ 2

/-- Temporal action between two slices. -/
noncomputable def tA (V : SL n) (g : SG n) (V' : SL n) : ℝ := ∑ e : Fin 2 × Sx n, ‖(V e : ℍ[ℝ]) * g (e.2 + e2 e.1) - g e.2 * V' e‖ ^ 2

/-- Assembly of a configuration from its slices. -/
def asm (w : ZMod t → SL n × SG n) (e : Lk n t) : SU2 :=
  ![(w e.2.2.2).1 (0, (e.2.1, e.2.2.1)), (w e.2.2.2).1 (1, (e.2.1, e.2.2.1)), (w e.2.2.2).2 (e.2.1, e.2.2.1)] e.1

/-- The action in slices. -/
theorem St_asm (w : ZMod t → SL n × SG n) : St (fun i x => asm w (i, x)) = (∑ s, sA (w s).1 + ∑ s, tA (w s).1 (w s).2 (w (s + 1)).1) / 2 := by
  unfold St
  have a : ∑ x : Tx n t, ‖Fd (fun i x => asm w (i, x)) 0 1 x‖ ^ 2 = ∑ s, sA (w s).1 := by
    unfold sA
    simp only [Fintype.sum_prod_type]
    rw [sum_congr rfl fun a _ => sum_comm, sum_comm]
    refine sum_congr rfl fun s _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    simp [Fd, asm, es, e2, eta, tw, tws]
  have b : ∑ x : Tx n t, ‖Fd (fun i x => asm w (i, x)) 0 2 x‖ ^ 2 + ∑ x : Tx n t, ‖Fd (fun i x => asm w (i, x)) 1 2 x‖ ^ 2 = ∑ s, tA (w s).1 (w s).2 (w (s + 1)).1 := by
    unfold tA
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, sum_add_distrib]
    congr 1
    · rw [sum_congr rfl fun a _ => sum_comm, sum_comm]
      refine sum_congr rfl fun s _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      simp [Fd, asm, es, e2, eta]
    · rw [sum_congr rfl fun a _ => sum_comm, sum_comm]
      refine sum_congr rfl fun s _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      simp [Fd, asm, es, e2, eta]
  rw [a, ← b]; ring

variable (ν : Measure SU2) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

theorem asm_mp : MeasurePreserving (asm (n := n) (t := t)) (Measure.pi fun _ => (hp ν (Fin 2 × Sx n)).prod (hp ν (Sx n))) (hp ν (Lk n t)) := by
  have m : Measurable (asm (n := n) (t := t)) := by
    refine measurable_pi_lambda _ fun e => ?_
    obtain ⟨i, a, b, s⟩ := e
    fin_cases i
    · change Measurable fun w : ZMod t → SL n × SG n => (w s).1 (0, (a, b)); exact (measurable_pi_apply _).comp (measurable_fst.comp (measurable_pi_apply s))
    · change Measurable fun w : ZMod t → SL n × SG n => (w s).1 (1, (a, b)); exact (measurable_pi_apply _).comp (measurable_fst.comp (measurable_pi_apply s))
    · change Measurable fun w : ZMod t → SL n × SG n => (w s).2 (a, b); exact (measurable_pi_apply _).comp (measurable_snd.comp (measurable_pi_apply s))
  refine ⟨m, (Measure.pi_eq fun S mS => ?_).symm⟩
  rw [Measure.map_apply m (MeasurableSet.univ_pi mS)]
  have pre : asm (n := n) (t := t) ⁻¹' Set.univ.pi S = Set.univ.pi fun s => (Set.univ.pi fun e : Fin 2 × Sx n => S (![0, 1] e.1, (e.2.1, e.2.2, s))) ×ˢ
      (Set.univ.pi fun x : Sx n => S (2, (x.1, x.2, s))) := by
    ext w
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h s
      refine ⟨fun e => ?_, fun x => h (2, (x.1, x.2, s))⟩
      obtain ⟨i, a, b⟩ := e
      fin_cases i
      · exact h (0, (a, b, s))
      · exact h (1, (a, b, s))
    · rintro h ⟨i, a, b, s⟩
      fin_cases i
      · exact (h s).1 (0, (a, b))
      · exact (h s).1 (1, (a, b))
      · exact (h s).2 (a, b)
  rw [pre, Measure.pi_pi]
  simp only [Measure.prod_prod, Measure.pi_pi, Fintype.prod_prod_type, Fin.prod_univ_two, Fin.prod_univ_three, prod_mul_distrib]
  have sw : ∀ f : ZMod n → ZMod n → ZMod t → ℝ≥0∞, ∏ s, ∏ a, ∏ b, f a b s = ∏ a, ∏ b, ∏ s, f a b s := fun f => by
    rw [prod_comm]; exact prod_congr rfl fun a _ => prod_comm
  simp only [sw]
  rfl

/-- Weight of one step. -/
noncomputable def ti (β : ℝ) (V V' : SL n) (g : SG n) : ℝ := Real.exp (-(β / 4 * sA V + β / 2 * tA V g V' + β / 4 * sA V'))

/-- The transfer kernel. -/
noncomputable def tk (β : ℝ) (V V' : SL n) : ℝ := ∫ g, ti β V V' g ∂hp ν (Sx n)

theorem sA_cont : Continuous (sA (n := n)) := by
  have c : ∀ e, Continuous fun V : SL n => (V e : ℍ[ℝ]) := fun e => continuous_subtype_val.comp (continuous_apply e)
  unfold sA
  exact continuous_finsetSum _ fun x _ => (((c _).mul (c _)).sub (continuous_const.mul ((c _).mul (c _)))).norm.pow 2

theorem tA_cont : Continuous fun p : (SL n × SL n) × SG n => tA p.1.1 p.2 p.1.2 := by
  have c1 : ∀ e, Continuous fun p : (SL n × SL n) × SG n => (p.1.1 e : ℍ[ℝ]) := fun e => continuous_subtype_val.comp ((continuous_apply e).comp (continuous_fst.comp continuous_fst))
  have c2 : ∀ e, Continuous fun p : (SL n × SL n) × SG n => (p.1.2 e : ℍ[ℝ]) := fun e => continuous_subtype_val.comp ((continuous_apply e).comp (continuous_snd.comp continuous_fst))
  have c3 : ∀ x, Continuous fun p : (SL n × SL n) × SG n => (p.2 x : ℍ[ℝ]) := fun e => continuous_subtype_val.comp ((continuous_apply e).comp continuous_snd)
  unfold tA
  exact continuous_finsetSum _ fun x _ => (((c1 _).mul (c3 _)).sub ((c3 _).mul (c2 _))).norm.pow 2

theorem ti_cont (β : ℝ) : Continuous fun p : (SL n × SL n) × SG n => ti β p.1.1 p.1.2 p.2 :=
  (((continuous_const.mul (sA_cont.comp (continuous_fst.comp continuous_fst))).add (continuous_const.mul tA_cont)).add
    (continuous_const.mul (sA_cont.comp (continuous_snd.comp continuous_fst)))).neg.rexp

/-- Reflection of one step. -/
theorem tA_inv (V V' : SL n) (g : SG n) : tA V g⁻¹ V' = tA V' g V := by
  unfold tA
  refine sum_congr rfl fun e _ => ?_
  have i : ∀ u : SU2, ((u⁻¹ : SU2) : ℍ[ℝ]) * u = 1 := fun u => by rw [← Metric.unitSphere.coe_mul, inv_mul_cancel]; rfl
  have i' : ∀ u : SU2, (u : ℍ[ℝ]) * (u⁻¹ : SU2) = 1 := fun u => by rw [← Metric.unitSphere.coe_mul, mul_inv_cancel]; rfl
  have E : (V' e : ℍ[ℝ]) * g (e.2 + e2 e.1) - g e.2 * V e = -(g e.2 * ((V e : ℍ[ℝ]) * (g⁻¹) (e.2 + e2 e.1) - (g⁻¹) e.2 * V' e) * g (e.2 + e2 e.1)) := by
    simp only [Pi.inv_apply]
    rw [mul_sub, sub_mul]
    have a : (g e.2 : ℍ[ℝ]) * ((V e : ℍ[ℝ]) * ((g (e.2 + e2 e.1))⁻¹ : SU2)) * g (e.2 + e2 e.1) = g e.2 * V e := by
      rw [mul_assoc, mul_assoc, i, mul_one]
    have b : (g e.2 : ℍ[ℝ]) * (((g e.2)⁻¹ : SU2) * V' e) * g (e.2 + e2 e.1) = V' e * g (e.2 + e2 e.1) := by
      rw [← mul_assoc, i', one_mul]
    rw [a, b]; abel
  rw [E, norm_neg, norm_mul, norm_mul, su_norm, su_norm, one_mul, mul_one]

theorem ti_meas {Y : Type*} [MeasurableSpace Y] (β : ℝ) (f g : Y → SL n) (h : Y → SG n) (mf : Measurable f) (mg : Measurable g) (mh : Measurable h) :
    Measurable fun w => ENNReal.ofReal (ti β (f w) (g w) (h w)) := by
  have a := (ti_cont (n := n) β).measurable.ennreal_ofReal.comp ((mf.prodMk mg).prodMk mh)
  simp only [Function.comp_def] at a
  exact a

omit [NeZero n] in
/-- Haar measure is invariant under inversion. -/
theorem haar_inv : ν.IsInvInvariant := by
  haveI := haar_right ν
  haveI : IsProbabilityMeasure ν.inv := Measure.isProbabilityMeasure_map measurable_inv.aemeasurable
  have h := Measure.isMulInvariant_eq_smul_of_compactSpace ν.inv ν
  have u := congrArg (fun m : Measure SU2 => m Set.univ) h
  simp only [measure_univ, Measure.smul_apply] at u
  refine ⟨?_⟩
  have : Measure.haarScalarFactor ν.inv ν = 1 := by
    have u' : (1 : ℝ≥0∞) = (Measure.haarScalarFactor ν.inv ν : ℝ≥0∞) := by simpa [ENNReal.smul_def] using u
    exact_mod_cast u'.symm
  rw [this, one_smul] at h
  exact h

theorem ti_row (β : ℝ) (V V' : SL n) : Continuous (ti β V V') := by
  have h := (ti_cont (n := n) β).comp (continuous_const.prodMk continuous_id : Continuous fun g : SG n => ((V, V'), g))
  simp only [Function.comp_def] at h
  exact h

theorem ti_int (β : ℝ) (V V' : SL n) : Integrable (ti β V V') (hp ν (Sx n)) := int_c (hp ν (Sx n)) (ti_row β V V')

/-- The transfer kernel is a continuous symmetric positive kernel. -/
noncomputable def TK (β : ℝ) : CK (SL n) where
  k := tk ν β
  cont := by
    have := continuous_parametric_integral_of_continuous (μ := hp ν (Sx n)) (f := fun (p : SL n × SL n) (g : SG n) => ti β p.1 p.2 g) (ti_cont β) isCompact_univ
    simp only [Measure.restrict_univ] at this
    exact this
  symm V V' := by
    haveI := haar_inv ν
    haveI : (hp ν (Sx n)).IsInvInvariant := Measure.pi.isInvInvariant _
    unfold tk
    rw [← integral_inv_eq_self _ (hp ν (Sx n))]
    refine integral_congr_ae (.of_forall fun g => ?_)
    dsimp only
    unfold ti; rw [tA_inv]; congr 1; ring
  pos V V' := by
    exact integral_exp_pos (ti_int ν β V V')

set_option maxHeartbeats 400000 in
/-- Integration over pairs, index by index. -/
theorem split_int {ι A B : Type*} [Fintype ι] [MeasurableSpace A] [MeasurableSpace B] (μ : Measure A) (ρ : Measure B) [SigmaFinite μ] [SigmaFinite ρ]
    {G : (ι → A × B) → ℝ≥0∞} (mG : Measurable G) : ∫⁻ w, G w ∂Measure.pi (fun _ => μ.prod ρ)
      = ∫⁻ V : ι → A, ∫⁻ g : ι → B, G (fun s => (V s, g s)) ∂Measure.pi (fun _ => ρ) ∂Measure.pi (fun _ => μ) := by
  have mp := (measurePreserving_arrowProdEquivProdArrow A B ι (fun _ => μ) (fun _ => ρ)).symm
  have h := lintegral_prod (μ := Measure.pi fun _ : ι => μ) (ν := Measure.pi fun _ : ι => ρ) _ (mG.comp mp.measurable).aemeasurable
  exact (mp.lintegral_comp mG).symm.trans h

/-- The partition function. -/
noncomputable def Zp (n t : ℕ) [NeZero n] [NeZero t] (β : ℝ) : ℝ≥0∞ := ∫⁻ U, ENNReal.ofReal (Real.exp (-(β * St fun i x => U (i, x)))) ∂hp ν (Lk n t)

theorem ofReal_tk (β : ℝ) (V V' : SL n) : ENNReal.ofReal (tk ν β V V') = ∫⁻ g, ENNReal.ofReal (ti β V V' g) ∂hp ν (Sx n) :=
  ofReal_integral_eq_lintegral_ofReal (ti_int ν β V V') (.of_forall fun _ => (Real.exp_pos _).le)

/-- **The partition function is a closed chain of transfer kernels.** -/
theorem Zp_chain (β : ℝ) : Zp ν n t β = ∫⁻ V : ZMod t → SL n, ∏ s, ENNReal.ofReal (tk ν β (V s) (V (s + 1))) ∂Measure.pi (fun _ => hp ν (Fin 2 × Sx n)) := by
  have mE : Measurable fun U : Lk n t → SU2 => ENNReal.ofReal (Real.exp (-(β * St fun i x => U (i, x)))) :=
    (continuous_const.mul continuous_St).neg.rexp.measurable.ennreal_ofReal
  unfold Zp
  rw [← (asm_mp (n := n) (t := t) ν).lintegral_comp mE]
  have e : ∀ w : ZMod t → SL n × SG n, ENNReal.ofReal (Real.exp (-(β * St fun i x => asm w (i, x)))) = ∏ s, ENNReal.ofReal (ti β (w s).1 (w (s + 1)).1 (w s).2) := fun w => by
    unfold ti
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum, St_asm]
    congr 2
    have sh : ∑ s, sA (w (s + 1)).1 = ∑ s, sA (w s).1 := Equiv.sum_comp (Equiv.addRight (1 : ZMod t)) fun s => sA (w s).1
    rw [sum_neg_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sh]
    ring
  simp only [e]
  have mG : Measurable fun w : ZMod t → SL n × SG n => ∏ s, ENNReal.ofReal (ti β (w s).1 (w (s + 1)).1 (w s).2) :=
    Finset.measurable_prod _ fun s _ => ti_meas β (fun w : ZMod t → SL n × SG n => (w s).1) (fun w => (w (s + 1)).1) (fun w => (w s).2)
      (measurable_fst.comp (measurable_pi_apply s)) (measurable_fst.comp (measurable_pi_apply (s + 1))) (measurable_snd.comp (measurable_pi_apply s))
  rw [split_int _ _ mG]
  refine lintegral_congr fun V => ?_
  have := lintegral_pi_prod (hp ν (Sx n)) (f := fun s g => ENNReal.ofReal (ti β (V s) (V (s + 1)) g)) (fun s => (ti_row β _ _).measurable.ennreal_ofReal)
  simp only [ofReal_tk]
  exact this

end P4.Tor
