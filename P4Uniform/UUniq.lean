import P4Uniform.TCurv
import P4Uniform.GQuat

/-!
# Uniqueness of the transverse representative on the twisted torus

`u i x = √(1 - ‖a‖²) + a` with `a` imaginary and transverse. If a gauge transformation maps one such field to
another one, possibly up to a central sign `r` on the last layer of the third direction, then the transformation is `1` or
`-1` and `r = 1`. The two reference holonomies `± 1` therefore give disjoint sets of orbits, and each orbit is met
with exactly two gauge transformations.
-/

open Quaternion Finset

namespace P4.Tor
variable {n t : ℕ}

/-- Central sign on the last layer of the third direction. -/
def zz (r : ℝ) (i : Fin 3) (x : Tx n t) : ℝ := if i = 2 ∧ x.2.2.val + 1 = t then r else 1

theorem zz_one (i : Fin 3) (x : Tx n t) : zz 1 i x = 1 := by unfold zz; split_ifs <;> rfl

theorem zz_sq {r : ℝ} (hr : r = 1 ∨ r = -1) (i : Fin 3) (x : Tx n t) : zz r i x = 1 ∨ zz r i x = -1 := by
  unfold zz; split_ifs
  · exact hr
  · exact Or.inl rfl

/-- Conjugation by a unit quaternion. -/
theorem cj_nsq {u h k a : ℍ[ℝ]} (hh : ‖h‖ = 1) (hk : ‖k‖ = 1) (ha : a.re = 0) (sa : ‖a‖ ≤ 1 / 2) (hu : u = h * qs a * star k) :
    ‖u - 1‖ ^ 2 = ‖qs a - 1‖ ^ 2 + sg a * ‖k - h‖ ^ 2 - 2 * (h * a * star k).re := by
  have nh := nsq h
  have nk := nsq k
  rw [hh] at nh; rw [hk] at nk
  have s := sg_sq sa
  rw [nsq a, ha] at s
  have nu : ‖u‖ = 1 := by rw [hu, norm_mul, norm_mul, norm_star, hh, hk, norm_qs ha sa]; norm_num
  have a1 := nsq u
  have a2 := nsq (qs a)
  rw [nu] at a1; rw [norm_qs ha sa] at a2
  have e1 : ‖u - 1‖ ^ 2 = 2 - 2 * u.re := by rw [nsq]; simp; linarith
  have e2 : ‖qs a - 1‖ ^ 2 = 2 - 2 * (qs a).re := by rw [nsq]; simp; linarith
  have e3 : ‖k - h‖ ^ 2 = 2 - 2 * (h * star k).re := by rw [nsq]; simp; linarith
  have e4 : u.re = sg a * (h * star k).re + (h * a * star k).re := by
    rw [hu]; unfold qs
    rw [mul_add, add_mul, ← Quaternion.coe_commutes, mul_assoc, Quaternion.re_add]
    simp
  rw [e1, e2, e3, e4, qs_re ha]; ring

variable [NeZero n] [NeZero t]

/-- Covariant difference of a quaternion field with the central sign. -/
noncomputable def Dz (s : TSg) (r : ℝ) (i : Fin 3) (κ : Fld n t) (x : Tx n t) : ℍ[ℝ] := (zz r i x : ℍ[ℝ]) * Ts s i κ x - κ x

/-- Smallness of a link field as a multiplication operator, relative to covariant differences. -/
def Okr (s : TSg) (a : Fin 3 → Fld n t) (r : ℝ) : Prop := ∀ κ : Fld n t, (r = 1 → ∑ x, (κ x).re = 0) →
  ∑ i, ∑ x, ‖a i x‖ ^ 2 * ‖κ x‖ ^ 2 ≤ 1 / 16 * ∑ i, ∑ x, ‖Dz s r i κ x‖ ^ 2

/-- Transverse, imaginary, small. -/
structure Tr (s : TSg) (a : Fin 3 → Fld n t) : Prop where
  re : ∀ i x, (a i x).re = 0
  sm : ∀ i x, ‖a i x‖ ≤ 1 / 4
  dv : ∑ i, ((Ts s i).symm (a i) - a i) = 0

open scoped InnerProductSpace in
/-- The linear term of the gauge change is quadratic in the covariant differences. -/
theorem lin_term (s : TSg) {a : Fin 3 → Fld n t} (ha : Tr s a) {r : ℝ} (hr : r = 1 ∨ r = -1) (ho : Okr s a r) (h : Fld n t) :
    ∑ i, ∑ x, (h x * a i x * star ((zz r i x : ℍ[ℝ]) * Ts s i h x)).re ≤ 1 / 4 * ∑ i, ∑ x, ‖Dz s r i h x‖ ^ 2 := by
  -- subtract the mean of the real part when `r = 1`
  obtain ⟨c, hc⟩ : ∃ c : ℝ, (r = 1 → ∑ x, (h x - (c : ℍ[ℝ])).re = 0) ∧ (r ≠ 1 → c = 0) := by
    by_cases q : r = 1
    · refine ⟨(Fintype.card (Tx n t) : ℝ)⁻¹ * ∑ x, (h x).re, fun _ => ?_, fun k => absurd q k⟩
      have : (Fintype.card (Tx n t) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      simp only [Quaternion.re_sub, Quaternion.re_coe, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
      field_simp; ring
    · exact ⟨0, fun k => absurd k q, fun _ => rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : Fld n t, κ = WithLp.toLp 2 fun x => h x - (c : ℍ[ℝ]) := ⟨_, rfl⟩
  have kx : ∀ x, h x = (c : ℍ[ℝ]) + κ x := fun x => by rw [hκ]; simp
  have Tk : ∀ i x, Ts s i h x = (c : ℍ[ℝ]) + Ts s i κ x := fun i x => by
    rw [Ts_ap, Ts_ap, kx, mul_add, add_mul, ← Quaternion.coe_commutes, mul_assoc, umul_star (Ar_norm s.2 i x), mul_one]
  have zc : ∀ i x, zz r i x * c = c := fun i (x : Tx n t) => by
    by_cases q : r = 1
    · rw [q, zz_one, one_mul]
    · rw [hc.2 q, mul_zero]
  have Dk : ∀ i x, Dz s r i h x = Dz s r i κ x := fun i x => by
    unfold Dz
    rw [Tk, kx x, mul_add, ← Quaternion.coe_mul, zc]; abel
  have ok := ho κ fun q => by have := hc.1 q; rw [hκ]; exact this
  -- the part linear in `κ` vanishes
  have tL0 : c * ∑ i, ⟪a i, Ts s i κ - κ⟫_ℝ = 0 := by
    have : ∑ i, ⟪a i, Ts s i κ - κ⟫_ℝ = ⟪∑ i, ((Ts s i).symm (a i) - a i), κ⟫_ℝ := by
      rw [sum_inner]
      refine sum_congr rfl fun i _ => ?_
      rw [inner_sub_right, inner_sub_left]
      congr 1
      rw [← (Ts s i).inner_map_map ((Ts s i).symm (a i)), (Ts s i).apply_symm_apply]
    rw [this, ha.dv, inner_zero_left, mul_zero]
  have pt : ∀ i x, (h x * a i x * star ((zz r i x : ℍ[ℝ]) * Ts s i h x)).re
      ≤ c * ⟪a i x, (Ts s i κ - κ) x⟫_ℝ + (2 * (‖a i x‖ ^ 2 * ‖κ x‖ ^ 2) + 1 / 8 * ‖Dz s r i κ x‖ ^ 2) := fun i x => by
    have r0 := ha.re i x
    have zc' := zc i x
    have D : (zz r i x : ℍ[ℝ]) * Ts s i κ x = Dz s r i κ x + κ x := by unfold Dz; abel
    have e : (h x * a i x * star ((zz r i x : ℍ[ℝ]) * Ts s i h x)).re
        = c * ⟪a i x, (zz r i x : ℍ[ℝ]) * Ts s i κ x - κ x⟫_ℝ + (κ x * a i x * star (Dz s r i κ x)).re := by
      rw [Tk, mul_add, ← Quaternion.coe_mul, zc', D, kx x, Quaternion.inner_def]
      obtain ⟨A, hA⟩ : ∃ A, A = a i x := ⟨_, rfl⟩
      obtain ⟨B, hB⟩ : ∃ B, B = Dz s r i κ x := ⟨_, rfl⟩
      obtain ⟨C, hC⟩ : ∃ C, C = κ x := ⟨_, rfl⟩
      rw [← hA] at r0
      rw [← hA, ← hB, ← hC]
      simp [r0]; ring
    have cz : c * ⟪a i x, (zz r i x : ℍ[ℝ]) * Ts s i κ x - κ x⟫_ℝ = c * ⟪a i x, (Ts s i κ - κ) x⟫_ℝ := by
      by_cases q : r = 1
      · rw [q, zz_one, Quaternion.coe_one, one_mul]; rfl
      · rw [hc.2 q, zero_mul, zero_mul]
    have b : (κ x * a i x * star (Dz s r i κ x)).re ≤ ‖κ x‖ * ‖a i x‖ * ‖Dz s r i κ x‖ := by
      have := nsq (κ x * a i x * star (Dz s r i κ x))
      have m : ‖κ x * a i x * star (Dz s r i κ x)‖ = ‖κ x‖ * ‖a i x‖ * ‖Dz s r i κ x‖ := by rw [norm_mul, norm_mul, norm_star]
      rw [← m]
      refine le_trans (le_abs_self _) (abs_le_of_sq_le_sq ?_ (norm_nonneg _))
      rw [this]
      nlinarith [sq_nonneg (κ x * a i x * star (Dz s r i κ x)).imI, sq_nonneg (κ x * a i x * star (Dz s r i κ x)).imJ,
        sq_nonneg (κ x * a i x * star (Dz s r i κ x)).imK]
    rw [e, cz]
    nlinarith [sq_nonneg (4 * (‖κ x‖ * ‖a i x‖) - ‖Dz s r i κ x‖)]
  have S := sum_le_sum fun i (_ : i ∈ univ) => sum_le_sum fun x (_ : x ∈ univ) => pt i x
  simp only [sum_add_distrib, ← mul_sum] at S
  have I : ∑ i, ∑ x, ⟪a i x, (Ts s i κ - κ) x⟫_ℝ = ∑ i, ⟪a i, Ts s i κ - κ⟫_ℝ :=
    sum_congr rfl fun i _ => (PiLp.inner_apply _ _).symm
  rw [I, tL0] at S
  simp only [Dk]
  linarith

/-- Total distance from one. -/
noncomputable def dq (u : Fin 3 → Tx n t → ℍ[ℝ]) : ℝ := ∑ i, ∑ x, ‖u i x - 1‖ ^ 2

/-- Relation between two fields by a gauge transformation and a central sign. -/
def Rel (s : TSg) (r : ℝ) (h : Fld n t) (u u' : Fin 3 → Tx n t → ℍ[ℝ]) : Prop :=
  ∀ i x, u' i x = h x * u i x * star ((zz r i x : ℍ[ℝ]) * Ts s i h x)

theorem Ts_unit (s : TSg) (i : Fin 3) {h : Fld n t} (hh : ∀ x, ‖h x‖ = 1) (x : Tx n t) : ‖Ts s i h x‖ = 1 := by
  rw [Ts_ap, conj_norm (Ar_norm s.2 i x), hh]

theorem zT_unit (s : TSg) {r : ℝ} (hr : r = 1 ∨ r = -1) (i : Fin 3) {h : Fld n t} (hh : ∀ x, ‖h x‖ = 1) (x : Tx n t) :
    ‖(zz r i x : ℍ[ℝ]) * Ts s i h x‖ = 1 := by
  rw [norm_mul, Ts_unit s i hh, mul_one, Quaternion.norm_coe]
  rcases zz_sq hr i x with q | q <;> rw [q] <;> simp

/-- The distance from one grows along the orbit. -/
theorem gain (s : TSg) {a : Fin 3 → Fld n t} (ha : Tr s a) {r : ℝ} (hr : r = 1 ∨ r = -1) (ho : Okr s a r) {h : Fld n t}
    (hh : ∀ x, ‖h x‖ = 1) {u' : Fin 3 → Tx n t → ℍ[ℝ]} (hu : Rel s r h (fun i x => qs (a i x)) u') :
    dq (fun i x => qs (a i x)) + 3 / 10 * ∑ i, ∑ x, ‖Dz s r i h x‖ ^ 2 ≤ dq u' := by
  have L := lin_term s ha hr ho h
  have pt : ∀ i x, ‖qs (a i x) - 1‖ ^ 2 + (4 / 5 * ‖Dz s r i h x‖ ^ 2
      - 2 * (h x * a i x * star ((zz r i x : ℍ[ℝ]) * Ts s i h x)).re) ≤ ‖u' i x - 1‖ ^ 2 := fun i x => by
    have sm : ‖a i x‖ ≤ 1 / 2 := (ha.sm i x).trans (by norm_num)
    rw [cj_nsq (hh x) (zT_unit s hr i hh x) (ha.re i x) sm (hu i x)]
    have := mul_le_mul_of_nonneg_right (sg_ge sm) (sq_nonneg ‖Dz s r i h x‖)
    unfold Dz at this ⊢
    linarith
  have S := sum_le_sum fun i (_ : i ∈ univ) => sum_le_sum fun x (_ : x ∈ univ) => pt i x
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum] at S
  unfold dq
  linarith

/-- Zero covariant differences. -/
theorem ker_Dz (s : TSg) {r : ℝ} (hr : r = 1 ∨ r = -1) {h : Fld n t} (hh : ∀ x, ‖h x‖ = 1) (h0 : ∀ i x, Dz s r i h x = 0) :
    r = 1 ∧ ((∀ x, h x = 1) ∨ ∀ x, h x = -1) := by
  have T0 : ∀ i, i ≠ 2 → ∀ x, Ts s i h x = h x := fun i hi x => by
    have := h0 i x
    unfold Dz zz at this
    rw [if_neg (fun q => hi q.1), Quaternion.coe_one, one_mul] at this
    exact sub_eq_zero.1 this
  -- imaginary parts vanish
  obtain ⟨f, hf⟩ : ∃ f : Fld n t, f = WithLp.toLp 2 fun x => (h x).im := ⟨_, rfl⟩
  have fx : ∀ x, f x = (h x).im := fun x => by rw [hf]
  have fT : ∀ i, i ≠ 2 → Ts s i f - f = 0 := fun i hi => by
    ext1 x
    rw [PiLp.sub_apply, Ts_ap, fx, fx, ← Ts_im, ← Ts_ap, T0 i hi x, sub_self]; rfl
  have F := tfour_le s f fun x => by rw [fx]; simp
  rw [fT 0 (by decide), fT 1 (by decide)] at F
  have im0 : ∀ x, (h x).im = 0 := fun x => by
    have p : ‖f x‖ ^ 4 ≤ 0 := by
      refine (single_le_sum (f := fun x => ‖f x‖ ^ 4) (fun _ _ => by positivity) (mem_univ x)).trans (F.trans ?_)
      simp
    have : ‖f x‖ = 0 := by
      by_contra q
      have : 0 < ‖f x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm q)
      linarith [pow_pos this 4]
    rw [← fx]; exact norm_eq_zero.1 this
  have hc : ∀ x, h x = ((h x).re : ℍ[ℝ]) := fun x => by
    conv_lhs => rw [← Quaternion.re_add_im (h x), im0 x, add_zero]
  have st : ∀ i x, h x = (zz r i x : ℍ[ℝ]) * h (x + es i) := fun i x => by
    have := sub_eq_zero.1 (h0 i x)
    rw [Ts_ap, hc (x + es i), ← Quaternion.coe_commutes, mul_assoc, umul_star (Ar_norm s.2 i x), mul_one, ← hc] at this
    exact this.symm
  -- steps in the first two directions
  have s0 : ∀ (a : ℕ) (x : Tx n t), h (x + (((a : ZMod n)), 0, 0)) = h x := fun a => by
    induction a with
    | zero => intro x; exact congrArg (fun y => h y) (by ext <;> simp)
    | succ a ih =>
      intro x
      rw [← ih x, st 0 (x + ((a : ZMod n), 0, 0))]
      unfold zz; rw [if_neg (fun q => absurd q.1 (by decide)), Quaternion.coe_one, one_mul]
      exact congrArg (fun y => h y) (by ext <;> simp [es, add_assoc])
  have s1 : ∀ (b : ℕ) (x : Tx n t), h (x + (0, (b : ZMod n), 0)) = h x := fun b => by
    induction b with
    | zero => intro x; exact congrArg (fun y => h y) (by ext <;> simp)
    | succ b ih =>
      intro x
      rw [← ih x, st 1 (x + (0, (b : ZMod n), 0))]
      unfold zz; rw [if_neg (fun q => absurd q.1 (by decide)), Quaternion.coe_one, one_mul]
      exact congrArg (fun y => h y) (by ext <;> simp [es, add_assoc])
  have s2 : ∀ c : ℕ, c < t → h (0, 0, (c : ZMod t)) = h 0 := fun c => by
    induction c with
    | zero => intro _; exact congrArg (fun y => h y) (by ext <;> simp)
    | succ c ih =>
      intro hc'
      rw [← ih (by omega), st 2 (0, 0, (c : ZMod t))]
      have v : (c : ZMod t).val = c := ZMod.val_cast_of_lt (by omega)
      unfold zz; rw [if_neg (by rintro ⟨-, q⟩; simp only [v] at q; omega), Quaternion.coe_one, one_mul]
      exact congrArg (fun y => h y) (by ext <;> simp [es])
  have all : ∀ x, h x = h 0 := fun x => by
    obtain ⟨a, b, c⟩ := x
    have e : ((a, b, c) : Tx n t) = (0, 0, ((c.val : ℕ) : ZMod t)) + (0, ((b.val : ℕ) : ZMod n), 0) + (((a.val : ℕ) : ZMod n), 0, 0) := by
      ext <;> simp
    rw [e, s0, s1, s2 _ (ZMod.val_lt c)]
  have t0 : 0 < t := Nat.pos_of_ne_zero (NeZero.ne t)
  have wrap := st 2 (0, 0, ((t - 1 : ℕ) : ZMod t))
  have v : ((t - 1 : ℕ) : ZMod t).val = t - 1 := ZMod.val_cast_of_lt (by omega)
  unfold zz at wrap
  rw [if_pos ⟨rfl, by simp only [v]; omega⟩, all, all (_ + _)] at wrap
  have n0 : h 0 ≠ 0 := fun q => by have := hh 0; rw [q, norm_zero] at this; norm_num at this
  have r1 : r = 1 := by
    rcases hr with q | q
    · exact q
    · exfalso
      rw [q] at wrap
      have : (2 : ℝ) • h 0 = 0 := by
        rw [two_smul]; nth_rewrite 1 [wrap]; simp
      rcases smul_eq_zero.1 this with k | k
      · norm_num at k
      · exact n0 k
  refine ⟨r1, ?_⟩
  have sq1 : (h 0).re ^ 2 = 1 := by
    have := nsq (h 0)
    have i0 := im_nsq (h 0)
    rw [im0 0, norm_zero] at i0
    rw [hh 0] at this; nlinarith
  rcases mul_eq_zero.1 (show ((h 0).re - 1) * ((h 0).re + 1) = 0 by linarith) with q | q
  · left; intro x; rw [all, hc 0, show (h 0).re = 1 by linarith]; simp
  · right; intro x; rw [all, hc 0, show (h 0).re = -1 by linarith]; simp

/-- **Uniqueness.** -/
theorem uniq (s : TSg) {a b : Fin 3 → Fld n t} (ha : Tr s a) (hb : Tr s b) {r : ℝ} (hr : r = 1 ∨ r = -1) (oa : Okr s a r) (ob : Okr s b r)
    {h : Fld n t} (hh : ∀ x, ‖h x‖ = 1) (hu : Rel s r h (fun i x => qs (a i x)) (fun i x => qs (b i x))) :
    r = 1 ∧ ((∀ x, h x = 1) ∨ ∀ x, h x = -1) := by
  have g1 := gain s ha hr oa hh hu
  obtain ⟨k, hk⟩ : ∃ k : Fld n t, k = WithLp.toLp 2 fun x => star (h x) := ⟨_, rfl⟩
  have kx : ∀ x, k x = star (h x) := fun x => by rw [hk]
  have kn : ∀ x, ‖k x‖ = 1 := fun x => by rw [kx, norm_star, hh]
  have Tk : ∀ i x, Ts s i k x = star (Ts s i h x) := fun i x => by
    rw [Ts_ap, Ts_ap, kx, star_mul, star_mul, star_star, mul_assoc]
  have zk : ∀ i x, (zz r i x : ℍ[ℝ]) * Ts s i k x = star ((zz r i x : ℍ[ℝ]) * Ts s i h x) := fun i x => by
    rw [Tk, star_mul, Quaternion.star_coe, Quaternion.coe_commutes]
  have hu' : Rel s r k (fun i x => qs (b i x)) (fun i x => qs (a i x)) := fun i x => by
    have e := hu i x
    dsimp only at e ⊢
    have w := zT_unit s hr i hh x
    rw [zk, star_star, kx, e]
    obtain ⟨W, hW⟩ : ∃ W, W = (zz r i x : ℍ[ℝ]) * Ts s i h x := ⟨_, rfl⟩
    rw [← hW] at w ⊢
    calc _ = 1 * qs (a i x) * 1 := by noncomm_ring
      _ = (star (h x) * h x) * qs (a i x) * (star W * W) := by rw [ustar_mul (hh x), ustar_mul w]
      _ = _ := by noncomm_ring
  have g2 := gain s hb hr ob kn hu'
  have n1 : ∀ i x, 0 ≤ ‖Dz s r i h x‖ ^ 2 := fun _ _ => sq_nonneg _
  have p2 : 0 ≤ ∑ i, ∑ x, ‖Dz s r i k x‖ ^ 2 := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have z : ∑ i, ∑ x, ‖Dz s r i h x‖ ^ 2 ≤ 0 := by linarith
  refine ker_Dz s hr hh fun i x => ?_
  have q1 := single_le_sum (f := fun x => ‖Dz s r i h x‖ ^ 2) (fun x _ => n1 i x) (mem_univ x)
  have q2 := single_le_sum (f := fun i => ∑ x, ‖Dz s r i h x‖ ^ 2) (fun i _ => sum_nonneg fun x _ => n1 i x) (mem_univ i)
  have : ‖Dz s r i h x‖ = 0 := by nlinarith [norm_nonneg (Dz s r i h x)]
  exact norm_eq_zero.1 this

end P4.Tor
