import P4Uniform.UGeo
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The chart around the transverse fields on the twisted torus

`(τ, a) ↦ T(τ) · Σ(a)` with `Σ(a)` the transverse configuration and `T(τ)` a small gauge transformation. The chart is
smooth and injective.
-/

open Quaternion Finset MeasureTheory

namespace P4.Tor
variable {n t : ℕ} [NeZero n] [NeZero t]

/-- Gauge parameters of size at most `δ`. -/
def Bd (n t : ℕ) (δ : ℝ) : Set (V0 n t) := {y | ∀ x, ‖cq y x‖ ≤ δ}

/-- Admissible sets of transverse fields. -/
structure Dom (D : Set (Wt n t)) : Prop where
  cpt : IsCompact D
  tr : ∀ a ∈ D, Tr sp fun i => f1 i a.1
  okp : ∀ a ∈ D, Okr sp (fun i => f1 i a.1) 1
  okm : ∀ a ∈ D, Okr sp (fun i => f1 i a.1) (-1)

/-- The configuration as a word in quaternions. -/
noncomputable def wd (p : V0 n t × Wt n t) (e : Lk n t) : ℍ[ℝ] :=
  qs (cq p.1 e.2) * qs (cq p.2.1 e) * qs (-(Ts sp e.1 (f0 p.1) e.2))

omit [NeZero n] [NeZero t] in
theorem QQ_coe {ι : Type*} (y : ι × Fin 3 → ℝ) (i : ι) (h : ‖cq y i‖ ≤ 1) : (QQ 1 y i : ℍ[ℝ]) = qs (cq y i) := by
  have e : ((1 : ℝ) • fun c => y (i, c)) = fun c => y (i, c) := one_smul _ _
  unfold QQ
  rw [e, Qs_coe (by rw [← norm_iq']; exact h)]; rfl

theorem qs_star {p : ℍ[ℝ]} (h : p.re = 0) : star (qs p) = qs (-p) := by
  unfold qs sg; rw [norm_neg]; ext <;> simp [h]

theorem qs_conj {A p : ℍ[ℝ]} (hA : ‖A‖ = 1) : A * qs p * star A = qs (A * p * star A) := by
  unfold qs sg
  rw [conj_norm hA, mul_add, add_mul, ← Quaternion.coe_commutes, mul_assoc, umul_star hA, mul_one]

theorem ug_wd (p : V0 n t × Wt n t) (h1 : ∀ x, ‖cq p.1 x‖ ≤ 1) (h2 : ∀ e, ‖cq p.2.1 e‖ ≤ 1) (e : Lk n t) :
    (ug (QQ 1 p.1) (QQ 1 p.2.1) e : ℍ[ℝ]) = wd p e := by
  rw [ug_coe, QQ_coe _ _ (h1 _), QQ_coe _ _ (h2 _)]
  unfold wd
  congr 1
  have r : (Ts sp e.1 (f0 p.1) e.2).re = 0 := Ts_re (fun x => cq_re p.1 x) _ _
  rw [← qs_star r, Ts_ap, Ts_ap, ← qs_conj (Ar_norm sp.2 _ _)]
  congr 3
  exact QQ_coe _ _ (h1 _)

/-- Coordinates of the chart. -/
noncomputable def Pt (ζ : V1 n t) : V1 n t := fun q => co q.2 (wd (Lam.symm ζ) q.1)

theorem Ts_nrm (y : V0 n t) (e : Lk n t) : ‖Ts sp e.1 (f0 y) e.2‖ = ‖cq y (e.2 + es e.1)‖ := by
  rw [Ts_ap, conj_norm (Ar_norm sp.2 _ _)]; rfl

section region
variable {D : Set (Wt n t)} (hD : Dom D)
include hD

theorem dom_sm {a : Wt n t} (ha : a ∈ D) (e : Lk n t) : ‖cq a.1 e‖ ≤ 1 / 4 := (hD.tr a ha).sm e.1 e.2

/-- The word is a unit quaternion close to one. -/
theorem wd_near {p : V0 n t × Wt n t} (h1 : p.1 ∈ Bd n t (1 / 8)) (h2 : p.2 ∈ D) (e : Lk n t) :
    ‖wd p e‖ = 1 ∧ 1 / 2 ≤ (wd p e).re := by
  have a1 := h1 e.2
  have a2 := dom_sm hD h2 e
  have a3 : ‖-(Ts sp e.1 (f0 p.1) e.2)‖ ≤ 1 / 8 := by rw [norm_neg, Ts_nrm]; exact h1 _
  have r3 : (-(Ts sp e.1 (f0 p.1) e.2)).re = 0 := by
    rw [Quaternion.re_neg, Ts_re (fun x => cq_re p.1 x), neg_zero]
  obtain ⟨A, hA⟩ : ∃ A, A = qs (cq p.1 e.2) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = qs (cq p.2.1 e) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = qs (-(Ts sp e.1 (f0 p.1) e.2)) := ⟨_, rfl⟩
  have nA : ‖A‖ = 1 := hA ▸ norm_qs (cq_re _ _) (a1.trans (by norm_num))
  have nB : ‖B‖ = 1 := hB ▸ norm_qs (cq_re _ _) (a2.trans (by norm_num))
  have nC : ‖C‖ = 1 := hC ▸ norm_qs r3 (a3.trans (by norm_num))
  have dA : ‖A - 1‖ ≤ 1 / 4 := hA ▸ (qs_one (a1.trans (by norm_num))).trans (by linarith)
  have dB : ‖B - 1‖ ≤ 1 / 2 := hB ▸ (qs_one (a2.trans (by norm_num))).trans (by linarith)
  have dC : ‖C - 1‖ ≤ 1 / 4 := hC ▸ (qs_one (a3.trans (by norm_num))).trans (by linarith)
  have e1 : wd p e = A * B * C := by rw [hA, hB, hC]; rfl
  have n1 : ‖A * B * C‖ = 1 := by rw [norm_mul, norm_mul, nA, nB, nC]; norm_num
  have d : ‖A * B * C - 1‖ ≤ 1 := by
    have : A * B * C - 1 = (A - 1) * B * C + (B - 1) * C + (C - 1) := by noncomm_ring
    rw [this]
    refine (norm_add₃_le).trans ?_
    rw [norm_mul, norm_mul, norm_mul, nB, nC]; linarith
  rw [e1]
  exact ⟨n1, (near_im n1 (by nlinarith [norm_nonneg (A * B * C - 1)])).1⟩

omit hD [NeZero n] [NeZero t] in
theorem su_ne (U : SU2) (h : 0 < (U : ℍ[ℝ]).re) (h' : 0 < ((-U : SU2) : ℍ[ℝ]).re) : False := by
  have : ((-U : SU2) : ℍ[ℝ]) = -(U : ℍ[ℝ]) := rfl
  rw [this, Quaternion.re_neg] at h'; linarith

omit hD [NeZero n] [NeZero t] in
theorem T_re {δ : ℝ} (hδ : δ ≤ 1 / 8) {y : V0 n t} (h : y ∈ Bd n t δ) (x : Tx n t) : 0 < (QQ 1 y x : ℍ[ℝ]).re := by
  have := h x
  rw [QQ_coe _ _ (by linarith), qs_re (cq_re _ _)]
  linarith [sg_ge (p := cq y x) (by linarith)]

omit [NeZero n] [NeZero t] hD in
theorem QQ_inj {ι : Type*} {y z : ι × Fin 3 → ℝ} (hy : ∀ i, ‖cq y i‖ ≤ 1) (hz : ∀ i, ‖cq z i‖ ≤ 1) (h : QQ 1 y = QQ 1 z) : y = z := by
  refine cq_inj fun i => ?_
  have := congrArg (fun q : SU2 => (q : ℍ[ℝ]).im) (congrFun h i)
  rwa [QQ_coe _ _ (hy i), QQ_coe _ _ (hz i), qs_im (cq_re _ _), qs_im (cq_re _ _)] at this

/-- A gauge transformation between two transverse representatives is `1` or `-1`. -/
theorem two_reps {a b : Wt n t} (ha : a ∈ D) (hb : b ∈ D) {h : Tx n t → SU2} (e : ug h (QQ 1 a.1) = QQ 1 b.1) :
    (∀ x, h x = 1) ∨ ∀ x, h x = -1 := by
  have R : Rel sp 1 (qf h) (fun i x => qs (f1 i a.1 x)) (fun i x => qs (f1 i b.1 x)) := fun i x => by
    have := congrArg (fun q : SU2 => (q : ℍ[ℝ])) (congrFun e (i, x))
    rw [ug_coe, QQ_coe _ _ ((dom_sm hD ha _).trans (by norm_num)), QQ_coe _ _ ((dom_sm hD hb _).trans (by norm_num))] at this
    rw [zz_one, Quaternion.coe_one, one_mul]
    exact this.symm
  rcases (uniq sp (hD.tr a ha) (hD.tr b hb) (Or.inl rfl) (hD.okp a ha) (hD.okp b hb) (fun x => su_norm (h x)) R).2 with q | q
  · exact Or.inl fun x => Subtype.ext (q x)
  · exact Or.inr fun x => Subtype.ext (q x)

/-- **Injectivity of the chart.** -/
theorem chart_inj {δ : ℝ} (hδ : δ ≤ 1 / 8) {p q : V0 n t × Wt n t} (p1 : p.1 ∈ Bd n t δ) (p2 : p.2 ∈ D) (q1 : q.1 ∈ Bd n t δ) (q2 : q.2 ∈ D)
    (e : ug (QQ 1 p.1) (QQ 1 p.2.1) = ug (QQ 1 q.1) (QQ 1 q.2.1)) : p = q := by
  have e' : ug (fun x => (QQ 1 q.1 x)⁻¹ * QQ 1 p.1 x) (QQ 1 p.2.1) = QQ 1 q.2.1 := by
    rw [← ug_ug (fun x => (QQ 1 q.1 x)⁻¹), e, ug_ug]
    simp only [inv_mul_cancel]; exact ug_one _
  rcases two_reps hD p2 q2 e' with k | k
  · have h1 : QQ 1 p.1 = QQ 1 q.1 := by funext x; have := k x; exact (inv_mul_eq_one.1 this).symm
    have h2 : p.1 = q.1 := QQ_inj (fun x => (p1 x).trans (by linarith)) (fun x => (q1 x).trans (by linarith)) h1
    have h3 : QQ 1 p.2.1 = QQ 1 q.2.1 := by
      rw [← e']; simp only [k]; exact (ug_one _).symm
    refine Prod.ext h2 (Subtype.ext (QQ_inj (fun x => (dom_sm hD p2 x).trans (by norm_num)) (fun x => (dom_sm hD q2 x).trans (by norm_num)) h3))
  · exfalso
    have h1 : QQ 1 p.1 0 = -(QQ 1 q.1 0) := by
      have := inv_mul_eq_iff_eq_mul.1 (k 0)
      rw [this]; apply Subtype.ext; rw [Metric.unitSphere.coe_mul]; simp
    exact su_ne _ (T_re hδ q1 0) (h1 ▸ T_re hδ p1 0)

/-! ### Smoothness -/

omit hD in
theorem qs_cd {p : ℍ[ℝ]} (h : ‖p‖ < 1) : ContDiffAt ℝ 2 qs p := by
  have e : qs = fun p : ℍ[ℝ] => √(1 - ‖p‖ ^ 2) • (1 : ℍ[ℝ]) + p := by
    funext p; unfold qs sg; congr 1; ext <;> simp
  rw [e]
  have pos : 1 - ‖p‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg p]
  exact (((contDiffAt_const.sub (contDiffAt_id.norm_sq ℝ)).sqrt pos).smul contDiffAt_const).add contDiffAt_id

omit hD [NeZero n] [NeZero t] in
/-- Evaluation of coordinates as a linear map. -/
noncomputable def cqL {ι : Type*} [Fintype ι] (i : ι) : (ι × Fin 3 → ℝ) →L[ℝ] ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap { toFun := fun y => cq y i, map_add' := fun y z => cq_add y z i, map_smul' := fun s y => cq_smul s y i }

omit hD in
noncomputable def TfL (e : Lk n t) : V0 n t →L[ℝ] ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => -(Ts sp e.1 (f0 y) e.2)
      map_add' := fun y z => by rw [map_add, map_add, PiLp.add_apply, neg_add]
      map_smul' := fun s y => by rw [map_smul, map_smul, PiLp.smul_apply, smul_neg]; rfl }

omit hD [NeZero n] [NeZero t] in
noncomputable def coL (c : Fin 3) : ℍ[ℝ] →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap { toFun := co c, map_add' := co_add c, map_smul' := fun s q => co_smul' c s q }

theorem Pt_cd {p : V0 n t × Wt n t} (h1 : p.1 ∈ Bd n t (1 / 8)) (h2 : p.2 ∈ D) : ContDiffAt ℝ 2 (Pt (n := n) (t := t)) (Lam p) := by
  rw [contDiffAt_pi]
  intro q
  have e : (fun ζ : V1 n t => Pt ζ q) = fun ζ => coL q.2 (qs (cqL q.1.2 (Lam.symm ζ).1) * qs (cqL q.1 ((Wt n t).subtypeL (Lam.symm ζ).2))
      * qs (TfL q.1 (Lam.symm ζ).1)) := rfl
  rw [e]
  have s1 : ContDiffAt ℝ 2 (fun ζ : V1 n t => (Lam.symm ζ).1) (Lam p) := 
    ((ContinuousLinearMap.fst ℝ (V0 n t) (Wt n t)).comp (Lam (n := n) (t := t)).symm.toContinuousLinearMap).contDiff.contDiffAt
  have s2 : ContDiffAt ℝ 2 (fun ζ : V1 n t => (Lam.symm ζ).2) (Lam p) := 
    ((ContinuousLinearMap.snd ℝ (V0 n t) (Wt n t)).comp (Lam (n := n) (t := t)).symm.toContinuousLinearMap).contDiff.contDiffAt
  have back : Lam.symm (Lam p) = p := Lam.symm_apply_apply p
  have a1 : ‖cqL q.1.2 (Lam.symm (Lam p)).1‖ < 1 := by rw [back]; exact lt_of_le_of_lt (h1 _) (by norm_num)
  have a2 : ‖cqL q.1 ((Wt n t).subtypeL (Lam.symm (Lam p)).2)‖ < 1 := by
    rw [back]; exact lt_of_le_of_lt (dom_sm hD h2 _) (by norm_num)
  have a3 : ‖TfL q.1 (Lam.symm (Lam p)).1‖ < 1 := by
    rw [back]
    change ‖-(Ts sp q.1.1 (f0 p.1) q.1.2)‖ < 1
    rw [norm_neg, Ts_nrm]; exact lt_of_le_of_lt (h1 _) (by norm_num)
  refine (coL q.2).contDiff.contDiffAt.comp _ (((?_ : ContDiffAt ℝ 2 _ _).mul ?_).mul ?_)
  · exact (qs_cd a1).comp (Lam p) ((cqL q.1.2).contDiff.contDiffAt.comp (Lam p) s1)
  · exact (qs_cd a2).comp (Lam p) ((cqL q.1).contDiff.contDiffAt.comp (Lam p) ((Wt n t).subtypeL.contDiff.contDiffAt.comp (Lam p) s2))
  · exact (qs_cd a3).comp (Lam p) ((TfL q.1).contDiff.contDiffAt.comp (Lam p) s1)

end region

end P4.Tor
