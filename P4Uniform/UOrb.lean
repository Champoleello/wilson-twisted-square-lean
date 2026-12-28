import P4Uniform.Haar
import P4Uniform.Tree
import P4Uniform.TStat
import P4Uniform.UUniq

/-!
# Gauge action on the links relative to the reference, and integration over its orbits

`u = U A⁻¹` are the links relative to the flat reference `A` with holonomies `i, j, 1`. A gauge transformation `h` acts by
`h(x) u_i(x) (τ_i h)(x)⁻¹`, with the covariant shift `τ_i`.
-/

open Quaternion Finset MeasureTheory ENNReal

namespace P4.Tor
variable {n t : ℕ}

/-- Links of the torus. -/
abbrev Lk (n t : ℕ) := Fin 3 × Tx n t

/-- The positive sign. -/
def sp : TSg := ⟨1, Or.inl rfl⟩

/-- Reference links in the group. -/
noncomputable def As (s : TSg) (i : Fin 3) (x : Tx n t) : SU2 := ⟨Ar s.1 i x, mem_sphere_zero_iff_norm.2 (Ar_norm s.2 i x)⟩

/-- Covariant shift of a group valued field. -/
noncomputable def sh (h : Tx n t → SU2) (i : Fin 3) (x : Tx n t) : SU2 := As sp i x * h (x + es i) * (As sp i x)⁻¹

/-- Gauge action. -/
noncomputable def ug (h : Tx n t → SU2) (u : Lk n t → SU2) : Lk n t → SU2 := fun e => h e.2 * u e * (sh h e.1 e.2)⁻¹

theorem sh_mul (h k : Tx n t → SU2) (i : Fin 3) (x : Tx n t) : sh (fun x => h x * k x) i x = sh h i x * sh k i x := by
  unfold sh; group

theorem ug_ug (h k : Tx n t → SU2) (u : Lk n t → SU2) : ug h (ug k u) = ug (fun x => h x * k x) u := by
  funext e; unfold ug; rw [sh_mul]; group

theorem ug_one (u : Lk n t → SU2) : ug (fun _ => 1) u = u := by funext e; simp [ug, sh]

variable [NeZero n] [NeZero t]

/-- The field of quaternions of a group valued field. -/
noncomputable def qf (h : Tx n t → SU2) : Fld n t := WithLp.toLp 2 fun x => (h x : ℍ[ℝ])

theorem sh_coe (h : Tx n t → SU2) (i : Fin 3) (x : Tx n t) : (sh h i x : ℍ[ℝ]) = Ts sp i (qf h) x := by
  unfold sh
  rw [Metric.unitSphere.coe_mul, Metric.unitSphere.coe_mul, su_inv]; rfl

theorem ug_coe (h : Tx n t → SU2) (u : Lk n t → SU2) (e : Lk n t) :
    (ug h u e : ℍ[ℝ]) = h e.2 * u e * star (Ts sp e.1 (qf h) e.2) := by
  unfold ug
  rw [Metric.unitSphere.coe_mul, Metric.unitSphere.coe_mul, su_inv, sh_coe]

omit [NeZero n] [NeZero t] in
theorem measurable_ug : Measurable fun q : (Tx n t → SU2) × (Lk n t → SU2) => ug q.1 q.2 := by
  unfold ug sh; fun_prop

variable (ν : Measure SU2) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]

theorem mp_ug (h : Tx n t → SU2) : MeasurePreserving (ug h) (hp ν (Lk n t)) (hp ν (Lk n t)) :=
  mp_pi ν (fun e : Lk n t => h e.2) fun e => (sh h e.1 e.2)⁻¹

/-- Haar measure of the gauge transformations that bring `u` into `O`. -/
noncomputable def ou (O : Set (Lk n t → SU2)) (u : Lk n t → SU2) : ℝ≥0∞ :=
  ∫⁻ k, O.indicator (1 : (Lk n t → SU2) → ℝ≥0∞) (ug k u) ∂hp ν (Tx n t)

/-- Measurability of an indicator along an action. -/
theorem ind_comp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {O : Set Y} (mO : MeasurableSet O) {F : Y → ℝ≥0∞} (mF : Measurable F)
    (g : X → Y → Y) (mg : Measurable fun q : X × Y => g q.1 q.2) : Measurable fun q : Y × X => O.indicator F (g q.2 q.1) :=
  (mF.indicator mO).comp (mg.comp measurable_swap)

theorem ind_slice {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {O : Set Y} (mO : MeasurableSet O)
    (g : X → Y → Y) (mg : Measurable fun q : X × Y => g q.1 q.2) (y : Y) : Measurable fun x : X => O.indicator (1 : Y → ℝ≥0∞) (g x y) :=
  (ind_comp mO measurable_one g mg).comp measurable_prodMk_left

variable {O : Set (Lk n t → SU2)} (mO : MeasurableSet O)
include mO

omit [NeZero n] [NeZero t] [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] ν in
theorem ou_joint {F : (Lk n t → SU2) → ℝ≥0∞} (mF : Measurable F) :
    Measurable fun q : (Lk n t → SU2) × (Tx n t → SU2) => O.indicator F (ug q.2 q.1) :=
  ind_comp mO mF ug measurable_ug

theorem measurable_ou : Measurable (ou ν O) := (ou_joint mO measurable_one).lintegral_prod_right'

omit [NeZero n] [NeZero t] [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] ν in
theorem ou_slice (u : Lk n t → SU2) : Measurable fun k : Tx n t → SU2 => O.indicator (1 : (Lk n t → SU2) → ℝ≥0∞) (ug k u) :=
  ind_slice mO ug measurable_ug u

theorem ou_inv (h : Tx n t → SU2) (u : Lk n t → SU2) : ou ν O (ug h u) = ou ν O u := by
  unfold ou
  rw [← (mp_pi ν (fun _ : Tx n t => 1) h).lintegral_comp (ou_slice mO u)]
  refine lintegral_congr fun k => ?_
  rw [ug_ug]; simp

theorem ou_ton {F : (Lk n t → SU2) → ℝ≥0∞} (mF : Measurable F) (iF : ∀ h u, F (ug h u) = F u) :
    ∫⁻ u, ou ν O u * F u ∂hp ν (Lk n t) = ∫⁻ u in O, F u ∂hp ν (Lk n t) := by
  have e1 : ∀ u, ou ν O u * F u = ∫⁻ k, O.indicator F (ug k u) ∂hp ν (Tx n t) := fun u => by
    unfold ou
    rw [← lintegral_mul_const _ (ou_slice mO u)]
    refine lintegral_congr fun k => ?_
    by_cases h : ug k u ∈ O
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, iF]; simp
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_mul]
  simp only [e1]
  rw [lintegral_lintegral_swap (ou_joint mO mF).aemeasurable]
  have e2 : ∀ k, ∫⁻ u, O.indicator F (ug k u) ∂hp ν (Lk n t) = ∫⁻ u, O.indicator F u ∂hp ν (Lk n t) := fun k =>
    (mp_ug ν k).lintegral_comp (mF.indicator mO)
  simp only [e2]
  rw [lintegral_const, measure_univ, mul_one, lintegral_indicator mO]

/-- Orbit formula with a known weight. -/
theorem ou_main {S : Set (Lk n t → SU2)} {v : ℝ≥0∞} (v0 : v ≠ 0) (h1 : ∀ u ∈ S, ou ν O u = v) (h2 : ∀ u, u ∉ S → ou ν O u = 0) :
    MeasurableSet S ∧ ∀ F : (Lk n t → SU2) → ℝ≥0∞, Measurable F → (∀ h u, F (ug h u) = F u) →
      v * ∫⁻ u in S, F u ∂hp ν (Lk n t) = ∫⁻ u in O, F u ∂hp ν (Lk n t) := by
  have mS : MeasurableSet S := by
    have : S = ou ν O ⁻¹' {0}ᶜ := by
      ext u; constructor
      · intro h; change ou ν O u ≠ 0; rw [h1 u h]; exact v0
      · intro h; by_contra h'; exact h (h2 u h')
    rw [this]; exact measurable_ou ν mO (measurableSet_singleton 0).compl
  refine ⟨mS, fun F mF iF => ?_⟩
  rw [← ou_ton ν mO mF iF, ← lintegral_const_mul _ mF, ← lintegral_indicator mS]
  refine lintegral_congr fun u => ?_
  by_cases hu : u ∈ S
  · rw [Set.indicator_of_mem hu, h1 u hu]
  · rw [Set.indicator_of_notMem hu, h2 u hu, zero_mul]

end P4.Tor
