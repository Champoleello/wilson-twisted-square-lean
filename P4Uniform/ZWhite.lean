import P4Uniform.ZSob
import P4Uniform.ZNorm
import P4Uniform.VJoin

/-!
# Whitened coordinates on the transverse fields, colour by colour

`Psi s` is a linear isomorphism from `ℝ^(T × 3)` to the transverse fields under which the energy is `∑ s²`.
-/

open Quaternion Finset MeasureTheory ENNReal

namespace P4.Tor

/-- A form given by an injective linear map to a Euclidean space is a sum of squares in suitable coordinates. -/
theorem exists_white {E ι : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Fintype ι] (D : E →ₗ[ℝ] EuclideanSpace ℝ ι)
    (inj : Function.Injective D) {d : ℕ} (hd : Module.finrank ℝ E = d) : ∃ Φ : (Fin d → ℝ) ≃ₗ[ℝ] E, ∀ y, ‖D (Φ y)‖ ^ 2 = ∑ i, y i ^ 2 := by
  have e := LinearEquiv.ofInjective D inj
  have hr : Module.finrank ℝ (LinearMap.range D) = d := by rw [← hd]; exact (LinearEquiv.ofInjective D inj).finrank_eq.symm
  let b := (stdOrthonormalBasis ℝ (LinearMap.range D)).reindex (finCongr hr)
  refine ⟨((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.trans b.repr.symm.toLinearEquiv).trans (LinearEquiv.ofInjective D inj).symm, fun y => ?_⟩
  have a : D ((((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.trans b.repr.symm.toLinearEquiv).trans (LinearEquiv.ofInjective D inj).symm) y)
      = (b.repr.symm (WithLp.toLp 2 y) : LinearMap.range D) := by
    have := (LinearEquiv.ofInjective D inj).apply_symm_apply (b.repr.symm (WithLp.toLp 2 y))
    exact congrArg Subtype.val this
  rw [a]
  change ‖b.repr.symm (WithLp.toLp 2 y)‖ ^ 2 = _
  rw [LinearIsometryEquiv.norm_map, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp

variable {n t : ℕ} [NeZero n] [NeZero t]

/-- Shifts act on colours by signs. -/
theorem co_Ts (i c : Fin 3) (f : Fld n t) (x : Tx n t) : co c (Ts sp i f x) = sc i c x * co c (f (x + es i)) := by
  obtain ⟨a, b, z⟩ := x
  fin_cases i
  · change co c (Ts sp 0 f (a, b, z)) = sc 0 c _ * co c (f ((a, b, z) + es 0))
    rw [T0_ap, es0]; fin_cases c <;> simp [co, sc]
  · change co c (Ts sp 1 f (a, b, z)) = sc 1 c _ * co c (f ((a, b, z) + es 1))
    rw [T1_ap, es1]; fin_cases c <;> simp [co, sc]
  · change co c (Ts sp 2 f (a, b, z)) = sc 2 c _ * co c (f ((a, b, z) + es 2))
    rw [Ts_ap]
    have : (Ar sp.1 2 ((a, b, z) : Tx n t)) = 1 := by simp [Ar, sp]
    rw [this]; simp [sc]

theorem co_Ts_symm (i c : Fin 3) (f : Fld n t) (x : Tx n t) : co c ((Ts sp i).symm f x) = sc i c (x - es i) * co c (f (x - es i)) := by
  have h := co_Ts i c ((Ts sp i).symm f) (x - es i)
  rw [(Ts sp i).apply_symm_apply, sub_add_cancel] at h
  rw [h, ← mul_assoc, ← sq, sc_sq, one_mul]

/-- The energy, colour by colour. -/
theorem Kn_col (a : V1 n t) : Kn (fun i => f1 i a) = ∑ c, ∑ j, Ec c fun x => a ((j, x), c) := by
  have h : ∀ i j x, ‖(Ts sp i (f1 j a) - f1 j a) x‖ ^ 2 = ∑ c, Dc i c (fun x => a ((j, x), c)) x ^ 2 := fun i j x => by
    have r : ((Ts sp i (f1 j a) - f1 j a) x).re = 0 := by
      rw [PiLp.sub_apply, Quaternion.re_sub, Ts_re (fun x => cq_re a _)]; exact sub_zero _
    rw [← sum_co r]
    refine sum_congr rfl fun c _ => ?_
    rw [PiLp.sub_apply, co_sub, co_Ts, f1_ap, f1_ap]
    unfold cq; rw [co_iq, co_iq]; rfl
  unfold Kn Ec
  simp only [PiLp.norm_sq_eq_of_L2, h]
  rw [sum_comm]
  calc _ = ∑ j, ∑ i, ∑ c, ∑ x, Dc i c (fun x => a ((j, x), c)) x ^ 2 := sum_congr rfl fun j _ => sum_congr rfl fun i _ => sum_comm
    _ = ∑ j, ∑ c, ∑ i, ∑ x, Dc i c (fun x => a ((j, x), c)) x ^ 2 := sum_congr rfl fun j _ => sum_comm
    _ = _ := sum_comm

/-- Divergence for one colour. -/
def dvc (c : Fin 3) : (Lk n t → ℝ) →ₗ[ℝ] (Tx n t → ℝ) where
  toFun w x := ∑ i, (sc i c (x - es i) * w (i, x - es i) - w (i, x))
  map_add' v w := by funext x; simp only [Pi.add_apply, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  map_smul' r w := by funext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]; exact sum_congr rfl fun i _ => by ring

/-- Gradient for one colour. -/
def grc (c : Fin 3) : (Tx n t → ℝ) →ₗ[ℝ] (Lk n t → ℝ) where
  toFun φ e := Dc e.1 c φ e.2
  map_add' v w := by funext x; simp only [Dc, Pi.add_apply]; ring
  map_smul' r w := by funext x; simp only [Dc, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem adj_c (c : Fin 3) (φ : Tx n t → ℝ) (w : Lk n t → ℝ) : ∑ x, φ x * dvc c w x = ∑ e, grc c φ e * w e := by
  rw [Fintype.sum_prod_type (f := fun e : Lk n t => grc c φ e * w e)]
  change ∑ x, φ x * ∑ i, (sc i c (x - es i) * w (i, x - es i) - w (i, x)) = ∑ i, ∑ x, (sc i c x * φ (x + es i) - φ x) * w (i, x)
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_sub, sub_mul, sum_sub_distrib]
  congr 1
  rw [← Equiv.sum_comp (Equiv.addRight (es i))]
  refine sum_congr rfl fun x _ => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right]; ring

theorem Ec_grc (c : Fin 3) (φ : Tx n t → ℝ) : ∑ x, φ x * dvc c (grc c φ) x = Ec c φ := by
  rw [adj_c, Fintype.sum_prod_type]; unfold Ec
  exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => (sq _).symm

theorem Ec_zero {c : Fin 3} {φ : Tx n t → ℝ} (h : Ec c φ = 0) : φ = 0 := by
  have := c_two c φ
  rw [h, mul_zero] at this
  funext x
  have a := (single_le_sum (f := fun x => φ x ^ 2) (fun _ _ => sq_nonneg _) (mem_univ x)).trans this
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm a (sq_nonneg _))

/-- Laplacian for one colour. -/
def lpc (c : Fin 3) : (Tx n t → ℝ) →ₗ[ℝ] (Tx n t → ℝ) := (dvc c).comp (grc c)

theorem lpc_inj (c : Fin 3) : Function.Injective (lpc (n := n) (t := t) c) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro φ h
  refine Ec_zero (c := c) ?_
  rw [← Ec_grc]
  change ∑ x, φ x * lpc c φ x = 0
  rw [h]; simp

theorem dvc_surj (c : Fin 3) : Function.Surjective (dvc (n := n) (t := t) c) := by
  have : Function.Surjective (lpc (n := n) (t := t) c) := LinearMap.injective_iff_surjective.1 (lpc_inj c)
  intro y
  obtain ⟨φ, h⟩ := this y
  exact ⟨grc c φ, h⟩

/-- Transverse link functions of one colour. -/
abbrev Wc (n t : ℕ) [NeZero n] [NeZero t] (c : Fin 3) : Submodule ℝ (Lk n t → ℝ) := LinearMap.ker (dvc (n := n) (t := t) c)

/-- Number of transverse modes of one colour. -/
abbrev Nm (n t : ℕ) [NeZero n] [NeZero t] : ℕ := 2 * Fintype.card (Tx n t)

theorem rank_Wc (c : Fin 3) : Module.finrank ℝ (Wc n t c) = Nm n t := by
  have h := LinearMap.finrank_range_add_finrank_ker (dvc (n := n) (t := t) c)
  rw [LinearMap.range_eq_top.2 (dvc_surj c), finrank_top, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    Fintype.card_prod (Fin 3), Fintype.card_fin] at h
  change Module.finrank ℝ (LinearMap.ker (dvc (n := n) (t := t) c)) = _
  unfold Nm; omega

/-- All differences of a link function of one colour. -/
def dfc (c : Fin 3) : Wc n t c →ₗ[ℝ] EuclideanSpace ℝ ((Fin 3 × Fin 3) × Tx n t) where
  toFun w := WithLp.toLp 2 fun p => Dc p.1.1 c (fun x => w.1 (p.1.2, x)) p.2
  map_add' v w := by ext p; simp only [Dc, Submodule.coe_add, Pi.add_apply, PiLp.add_apply]; ring
  map_smul' r w := by ext p; simp only [Dc, Submodule.coe_smul, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Energy of a link function of one colour. -/
def El (c : Fin 3) (w : Lk n t → ℝ) : ℝ := ∑ j, Ec c fun x => w (j, x)

theorem El_nonneg (c : Fin 3) (w : Lk n t → ℝ) : 0 ≤ El c w := sum_nonneg fun _ _ => Ec_nonneg _ _

theorem dfc_norm (c : Fin 3) (w : Wc n t c) : ‖dfc c w‖ ^ 2 = El c w.1 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fintype.sum_prod_type, Fintype.sum_prod_type, sum_comm]
  unfold El Ec
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => sum_congr rfl fun x _ => ?_
  rw [Real.norm_eq_abs, sq_abs]; rfl

theorem El_zero {c : Fin 3} {w : Lk n t → ℝ} (h : El c w = 0) : w = 0 := by
  funext ⟨j, x⟩
  have := (sum_eq_zero_iff_of_nonneg fun j _ => Ec_nonneg c fun x => w (j, x)).1 h j (mem_univ j)
  exact congrFun (Ec_zero this) x

theorem dfc_inj (c : Fin 3) : Function.Injective (dfc (n := n) (t := t) c) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w h
  have := dfc_norm c w
  rw [h, norm_zero] at this
  exact Subtype.ext (El_zero (by linarith))

/-- Whitened coordinates for one colour. -/
noncomputable def Ph (c : Fin 3) : (Fin (Nm n t) → ℝ) ≃ₗ[ℝ] Wc n t c := (exists_white (dfc c) (dfc_inj c) (rank_Wc c)).choose

theorem El_Ph (c : Fin 3) (y : Fin (Nm n t) → ℝ) : El c (Ph c y).1 = ∑ i, y i ^ 2 := by
  rw [← dfc_norm]; exact (exists_white (dfc c) (dfc_inj c) (rank_Wc c)).choose_spec y

/-- Single colour coordinates in the form used by `Cub`. -/
abbrev X1 (n t : ℕ) [NeZero n] [NeZero t] := Empty ⊕ (Empty ⊕ Fin (Nm n t)) → ℝ
/-- All coordinates. -/
abbrev X3 (n t : ℕ) [NeZero n] [NeZero t] := (Empty × Fin 3) ⊕ ((Empty × Fin 3) ⊕ (Fin (Nm n t) × Fin 3)) → ℝ

/-- The link functional in whitened coordinates. -/
noncomputable def Lw (c : Fin 3) (e : Lk n t) : X1 n t →ₗ[ℝ] ℝ where
  toFun x := (Ph c fun k => x (.inr (.inr k))).1 e
  map_add' x y := by
    have : (fun k => (x + y) (.inr (.inr k))) = (fun k => x (.inr (.inr k))) + fun k => y (.inr (.inr k)) := rfl
    rw [this, map_add]; rfl
  map_smul' r x := by
    have : (fun k => (r • x) (.inr (.inr k))) = r • fun k => x (.inr (.inr k)) := rfl
    rw [this, map_smul]; rfl

/-- The reference forms: no endpoint modes and unit stiffness. -/
def m0 : Empty → ℝ := fun _ => 1
def k1 (n t : ℕ) [NeZero n] [NeZero t] : Fin (Nm n t) → ℝ := fun _ => 1

theorem Nsq_one (x : X1 n t) : Nsq m0 (k1 n t) x = ∑ k, x (.inr (.inr k)) ^ 2 := by
  unfold Nsq k1; simp

theorem El_Lw (c : Fin 3) (x : X1 n t) : El c (fun e => Lw c e x) = Nsq m0 (k1 n t) x := by
  rw [Nsq_one]; exact El_Ph c _

theorem mem_Wt (a : V1 n t) : a ∈ Wt n t ↔ ∀ c, (fun e => a (e, c)) ∈ Wc n t c := by
  have h : ∀ c x, dvL a (x, c) = dvc c (fun e => a (e, c)) x := fun c x => by
    change co c ((∑ i, ((Ts sp i).symm (f1 i a) - f1 i a)) x) = ∑ i, (sc i c (x - es i) * a ((i, x - es i), c) - a ((i, x), c))
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [PiLp.add_apply, PiLp.sub_apply, co_add, co_sub, co_Ts_symm, f1_ap]
    unfold cq; simp only [co_iq]
  constructor
  · intro ha c
    rw [LinearMap.mem_ker] at ha ⊢
    funext x; rw [← h, ha]; rfl
  · intro ha
    rw [LinearMap.mem_ker]
    funext ⟨x, c⟩
    rw [h]; have := ha c; rw [LinearMap.mem_ker] at this; rw [this]; rfl

/-- The transverse field with given whitened coordinates. -/
noncomputable def PsL : X3 n t →ₗ[ℝ] Wt n t where
  toFun s := ⟨fun p => Lw p.2 p.1 (cl3 p.2 s), (mem_Wt _).2 fun c => (Ph c fun k => cl3 c s (.inr (.inr k))).2⟩
  map_add' s s' := by
    apply Subtype.ext; funext p
    change Lw p.2 p.1 (cl3 p.2 (s + s')) = Lw p.2 p.1 (cl3 p.2 s) + Lw p.2 p.1 (cl3 p.2 s')
    rw [cl_add, map_add]
  map_smul' r s := by
    apply Subtype.ext; funext p
    change Lw p.2 p.1 (cl3 p.2 (r • s)) = r * Lw p.2 p.1 (cl3 p.2 s)
    have : cl3 p.2 (r • s) = r • cl3 p.2 s := by ext (j | j | k) <;> rfl
    rw [this, map_smul]; rfl

theorem PsL_ap (s : X3 n t) (e : Lk n t) (c : Fin 3) : (PsL s).1 (e, c) = Lw c e (cl3 c s) := rfl

/-- The energy of all colours. -/
theorem Nsq_all (s : X3 n t) : Nsq (fun p : Empty × Fin 3 => m0 p.1) (fun p : Fin (Nm n t) × Fin 3 => k1 n t p.1) s = Kn (fa (PsL s)) := by
  rw [Nsq_cl]
  change _ = Kn (fun i => f1 i (PsL s).1)
  rw [Kn_col]
  exact sum_congr rfl fun c _ => (El_Lw c _).symm

theorem Nsq_all' (s : X3 n t) : Nsq (fun p : Empty × Fin 3 => m0 p.1) (fun p : Fin (Nm n t) × Fin 3 => k1 n t p.1) s = ∑ k, s k ^ 2 := by
  unfold Nsq k1; simp

theorem PsL_inj : Function.Injective (PsL (n := n) (t := t)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro s h
  have := Nsq_all s
  rw [h, Nsq_all'] at this
  have z : Kn (fa (0 : Wt n t)) = 0 := by
    change Kn (fun i => f1 i (0 : V1 n t)) = 0
    unfold Kn; simp
  rw [z] at this
  funext k
  exact pow_eq_zero_iff two_ne_zero |>.1 ((sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 this k (mem_univ k))

theorem rank_Wt : Module.finrank ℝ (Wt n t) = 3 * Nm n t := by
  have h := (LinearEquiv.ofBijective LamL ⟨LamL_inj (n := n) (t := t), LamL_surj⟩).finrank_eq
  rw [Module.finrank_prod] at h
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin] at h
  unfold Nm; simp only [Fintype.card_prod]; omega

/-- **Whitened coordinates.** -/
noncomputable def Psi : X3 n t ≃L[ℝ] Wt n t :=
  (LinearEquiv.ofBijective PsL ⟨PsL_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [rank_Wt, Module.finrank_fintype_fun_eq_card]; simp; ring)).1 PsL_inj⟩).toContinuousLinearEquiv

theorem Psi_ap (s : X3 n t) : Psi s = PsL s := rfl

end P4.Tor
