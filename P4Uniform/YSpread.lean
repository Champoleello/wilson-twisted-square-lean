import P4Uniform.UOrb

/-!
# Spreading a holonomy defect along one direction

The links of direction `i` on the last layer may be far from the reference. The gauge transformation
`qs (-(x_i / m) W)`, with `W` the imaginary part of that link, distributes the defect over the whole line. The links of the
other directions change by the curvature on the last layer and by their own values next to it.
-/

open Quaternion Finset

namespace P4.Tor

theorem dist_gauge {a b u : ℍ[ℝ]} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : ‖a * u * star b - 1‖ ≤ ‖u - 1‖ + ‖a - b‖ := by
  have e : a * u * star b - 1 = a * (u - 1) * star b + (a - b) * star b := by
    have := umul_star hb
    calc _ = a * u * star b - b * star b := by rw [this]
      _ = _ := by noncomm_ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, norm_star, ha, hb]; simp

variable {n t : ℕ} [NeZero n] [NeZero t]

/-- Distance of a link from the reference. -/
noncomputable def bd (s : TSg) (V : Fin 3 → Tx n t → SU2) (i : Fin 3) (x : Tx n t) : ℝ := ‖ul s V i x - 1‖

theorem bd_nonneg (s : TSg) (V : Fin 3 → Tx n t → SU2) (i : Fin 3) (x : Tx n t) : 0 ≤ bd s V i x := norm_nonneg _

/-- Relative links after a gauge transformation. -/
theorem ul_ga' (s : TSg) (k : Tx n t → SU2) (V : Fin 3 → Tx n t → SU2) (j : Fin 3) (x : Tx n t) :
    ul s (ga k V) j x = k x * ul s V j x * star (Ts s j (qf k) x) := by
  rw [ul_ga, Ts_ap]
  change _ = (k x : ℍ[ℝ]) * ((V j x : ℍ[ℝ]) * star (Ar s.1 j x)) * star (Ar s.1 j x * (k (x + es j) : ℍ[ℝ]) * star (Ar s.1 j x))
  rw [star_mul, star_mul, star_star]
  calc _ = (k x : ℍ[ℝ]) * V j x * 1 * star (k (x + es j) : ℍ[ℝ]) * star (Ar s.1 j x) := by rw [mul_one]
    _ = _ := by rw [← ustar_mul (Ar_norm s.2 j x)]; noncomm_ring

/-- Coordinates of one direction. -/
structure Dir (s : TSg) (i : Fin 3) (m : ℕ) (vl : Tx n t → ℕ) (pr pr0 : Tx n t → Tx n t) : Prop where
  lt : ∀ x, vl x < m
  step : ∀ x, vl x + 1 < m → vl (x + es i) = vl x + 1 ∧ pr (x + es i) = pr x
  last : ∀ x, vl x + 1 = m → vl (x + es i) = 0 ∧ pr x = x
  other : ∀ j, j ≠ i → ∀ x, vl (x + es j) = vl x ∧ pr (x + es j) = pr x + es j
  zero : ∀ x, pr x + es i = pr0 x
  ref : ∀ j, j ≠ i → ∀ x, Ar s.1 j (pr x) = Ar s.1 j x
  one : ∀ x, vl x + 1 < m → Ar s.1 i x = 1

/-- **Spreading.** -/
theorem spread {s : TSg} {i : Fin 3} {m : ℕ} {v : Tx n t → ℕ} {pr pr0 : Tx n t → Tx n t} (C : Dir s i m v pr pr0)
    (V : Fin 3 → Tx n t → SU2) (small : ∀ x, bd s V i (pr x) ≤ 1 / 2) :
    ∃ k : Tx n t → SU2, (∀ x, bd s (ga k V) i x ≤ (if v x + 1 = m then 0 else bd s V i x) + 2 / m * bd s V i (pr x)) ∧
      ∀ j, j ≠ i → ∀ x, bd s (ga k V) j x ≤ bd s V j x + 2 * (‖Fd V i j (pr x)‖ + bd s V j (pr x) + bd s V j (pr0 x)) := by
  obtain ⟨W, hW⟩ : ∃ W : Tx n t → ℍ[ℝ], W = fun x => (ul s V i (pr x)).im := ⟨_, rfl⟩
  have Wr : ∀ x, (W x).re = 0 := fun x => by rw [hW]; simp
  have Wn : ∀ x, ‖W x‖ ≤ bd s V i (pr x) := fun x => by
    have : W x = (ul s V i (pr x) - 1).im := by rw [hW]; ext <;> simp
    rw [this]; exact im_norm_le _
  have m0 : ∀ x : Tx n t, (0 : ℝ) < m := fun x => by exact_mod_cast (Nat.zero_le _).trans_lt (C.lt x)
  -- fractions of `W`
  have fr : ∀ x (r : ℝ), 0 ≤ r → r ≤ 1 → ‖-(r • W x)‖ ≤ 1 / 2 := fun x r r0 r1 => by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg r0]
    nlinarith [Wn x, small x, norm_nonneg (W x)]
  have fr' : ∀ x (r : ℝ), (-(r • W x)).re = 0 := fun x r => by simp [Wr]
  have c0 : ∀ x y : Tx n t, 0 ≤ (v y : ℝ) / m ∧ (v y : ℝ) / m ≤ 1 := fun x y =>
    ⟨div_nonneg (Nat.cast_nonneg _) (m0 x).le, (div_le_one (m0 x)).2 (by exact_mod_cast (C.lt y).le)⟩
  have un : ∀ x, ‖qs (-(((v x : ℝ) / m) • W x))‖ = 1 := fun x => norm_qs (fr' _ _) (fr x _ (c0 x x).1 (c0 x x).2)
  obtain ⟨k, hk⟩ : ∃ k : Tx n t → SU2, k = fun x => ⟨qs (-(((v x : ℝ) / m) • W x)), mem_sphere_zero_iff_norm.2 (un x)⟩ := ⟨_, rfl⟩
  have kx : ∀ x, (k x : ℍ[ℝ]) = qs (-(((v x : ℝ) / m) • W x)) := fun x => by rw [hk]
  have Tk : ∀ j x, Ts s j (qf k) x = Ar s.1 j x * (k (x + es j) : ℍ[ℝ]) * star (Ar s.1 j x) := fun j x => Ts_ap s j (qf k) x
  have base : ∀ j x, bd s (ga k V) j x ≤ bd s V j x + ‖(k x : ℍ[ℝ]) - Ts s j (qf k) x‖ := fun j x => by
    unfold bd; rw [ul_ga']
    exact dist_gauge (su_norm _) (by rw [Tk, conj_norm (Ar_norm s.2 _ _)]; exact su_norm _)
  refine ⟨k, fun x => ?_, fun j hj x => ?_⟩
  · have hm := m0 x
    rcases Nat.lt_or_ge (v x + 1) m with h | h
    · rw [if_neg (by omega)]
      refine (base i x).trans (add_le_add le_rfl ?_)
      obtain ⟨a, b⟩ := C.step x h
      have wb : W (x + es i) = W x := by rw [hW]; dsimp only; rw [b]
      rw [Tk, C.one x h, star_one, mul_one, one_mul, kx, kx, wb, a]
      have r1 : (((v x + 1 : ℕ) : ℝ)) / m ≤ 1 := (div_le_one hm).2 (by exact_mod_cast h.le)
      refine (qs_lip (fr x _ (c0 x x).1 (c0 x x).2) (fr x _ (by positivity) r1)).trans ?_
      have e : -(((v x : ℝ) / m) • W x) - -((((v x + 1 : ℕ) : ℝ) / m) • W x) = (1 / (m : ℝ)) • W x := by
        rw [neg_sub_neg, ← sub_smul]; congr 1; push_cast; ring
      rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have := mul_le_mul_of_nonneg_left (Wn x) (show 0 ≤ 2 / (m : ℝ) by positivity)
      calc _ = 2 / (m : ℝ) * ‖W x‖ := by ring
        _ ≤ _ := this
    · have h : v x + 1 = m := by have := C.lt x; omega
      rw [if_pos h, zero_add]
      obtain ⟨a, b⟩ := C.last x h
      have T1 : Ts s i (qf k) x = 1 := by
        rw [Tk, kx, a]; simp only [Nat.cast_zero, zero_div, zero_smul, neg_zero]
        rw [qs_zero, mul_one, umul_star (Ar_norm s.2 _ _)]
      have sm := small x
      have q : ul s V i x = qs (W x) := by
        have r := (near_im (ul_norm s V i (pr x)) (by unfold bd at sm; nlinarith [norm_nonneg (ul s V i (pr x) - 1)])).1
        rw [hW]; dsimp only
        rw [qs_of_unit (ul_norm s V i (pr x)) (by linarith), b]
      unfold bd
      rw [ul_ga', T1, star_one, mul_one, q, kx]
      obtain ⟨r, hr⟩ : ∃ r, r = (v x : ℝ) / m := ⟨_, rfl⟩
      have w1 : ‖W x‖ ≤ 1 / 2 := (Wn x).trans sm
      have rw' : ‖r • W x‖ ≤ 1 / 2 := by have := fr x r (hr ▸ (c0 x x).1) (hr ▸ (c0 x x).2); rwa [norm_neg] at this
      have rr : (r • W x).re = 0 := by simp [Wr]
      have nr := norm_qs rr rw'
      have e : qs (-(r • W x)) * qs (W x) - 1 = star (qs (r • W x)) * (qs (W x) - qs (r • W x)) := by
        have s1 : star (qs (r • W x)) = qs (-(r • W x)) := by
          unfold qs sg; rw [norm_neg]; ext <;> simp [Wr]
        rw [mul_sub, ustar_mul nr, s1]
      rw [← hr, e, norm_mul, norm_star, nr, one_mul]
      refine (qs_lip w1 rw').trans ?_
      have e2 : W x - r • W x = (1 / (m : ℝ)) • W x := by
        have : (1 : ℝ) - r = 1 / m := by
          rw [hr, eq_div_iff hm.ne', sub_mul, div_mul_cancel₀ _ hm.ne', one_mul]
          have : (v x : ℝ) + 1 = m := by exact_mod_cast h
          linarith
        rw [← this, sub_smul, one_smul]
      rw [e2, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have := mul_le_mul_of_nonneg_left (Wn x) (show 0 ≤ 2 / (m : ℝ) by positivity)
      unfold bd at this
      calc _ = 2 / (m : ℝ) * ‖W x‖ := by ring
        _ ≤ _ := this
  · refine (base j x).trans (add_le_add le_rfl ?_)
    obtain ⟨a, b⟩ := C.other j hj x
    obtain ⟨A, hA⟩ : ∃ A, A = Ar s.1 j x := ⟨_, rfl⟩
    have nA : ‖A‖ = 1 := hA ▸ Ar_norm s.2 j x
    obtain ⟨r, hr⟩ : ∃ r, r = (v x : ℝ) / m := ⟨_, rfl⟩
    have r0 : 0 ≤ r := hr ▸ (c0 x x).1
    have r1 : r ≤ 1 := hr ▸ (c0 x x).2
    have cj : A * qs (-(r • W (x + es j))) * star A = qs (-(r • (A * W (x + es j) * star A))) := by
      unfold qs sg
      rw [mul_add, add_mul, ← Quaternion.coe_commutes, mul_assoc _ A (star A), umul_star nA, mul_one]
      have e : A * -(r • W (x + es j)) * star A = -(r • (A * W (x + es j) * star A)) := by simp
      rw [← e, conj_norm nA]
    rw [Tk, kx, kx, a, ← hr, ← hA, cj]
    refine (qs_lip (fr x r r0 r1) ?_).trans ?_
    · have := fr (x + es j) r r0 r1
      rw [norm_neg, norm_smul] at this ⊢
      rwa [conj_norm nA]
    · refine mul_le_mul_of_nonneg_left ?_ two_pos.le
      have e : -(r • W x) - -(r • (A * W (x + es j) * star A)) = r • (A * W (x + es j) * star A - W x) := by rw [smul_sub]; abel
      rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg r0]
      obtain ⟨y, hy⟩ : ∃ y, y = pr x := ⟨_, rfl⟩
      have w : A * W (x + es j) * star A - W x = (Ts s j (ul s V i) y - ul s V i y).im := by
        rw [im_sub', Ts_ap, Ts_im, hy, C.ref j hj, ← hA, hW]; dsimp only; rw [b]
      have f := Fd_eq s V i j y
      have g : Ts s j (ul s V i) y - ul s V i y
          = -(ul s V i y * Ts s i (ul s V j) y - ul s V j y * Ts s j (ul s V i) y) + ul s V i y * (Ts s i (ul s V j) y - 1)
            - (ul s V j y - 1) * Ts s j (ul s V i) y := by noncomm_ring
      have nT : ‖Ts s j (ul s V i) y‖ = 1 := by rw [Ts_ap, conj_norm (Ar_norm s.2 _ _)]; exact ul_norm _ _ _ _
      have bnd : ‖Ts s j (ul s V i) y - ul s V i y‖ ≤ ‖Fd V i j y‖ + bd s V j (pr0 x) + bd s V j y := by
        rw [g]
        refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
        · rw [norm_neg, f]
        · rw [norm_mul, ul_norm, one_mul, Ts_sub_one, hy, C.zero]; exact le_rfl
        · rw [norm_mul, nT, mul_one]; exact le_rfl
      rw [w]
      have := (im_norm_le (Ts s j (ul s V i) y - ul s V i y)).trans bnd
      rw [← hy]
      exact (mul_le_of_le_one_left (norm_nonneg _) r1).trans (by linarith)

/-! ### The three directions -/

omit [NeZero n] [NeZero t] in
theorem val_add_one' {m : ℕ} [NeZero m] (a : ZMod m) (h : a.val + 1 < m) : (a + 1).val = a.val + 1 := by
  have : a + 1 = ((a.val + 1 : ℕ) : ZMod m) := by push_cast; rw [ZMod.natCast_zmod_val]
  rw [this, ZMod.val_cast_of_lt h]

omit [NeZero n] [NeZero t] in
theorem val_last {m : ℕ} [NeZero m] (a : ZMod m) (h : a.val + 1 = m) : a + 1 = 0 := by
  have : a + 1 = ((a.val + 1 : ℕ) : ZMod m) := by push_cast; rw [ZMod.natCast_zmod_val]
  rw [this, h, ZMod.natCast_self]

omit [NeZero n] [NeZero t] in
/-- The last coordinate is `-1`. -/
theorem val_neg_one' {m : ℕ} [NeZero m] : ((-1 : ZMod m)).val + 1 = m := by
  obtain ⟨N, rfl⟩ : ∃ N, m = N + 1 := ⟨m - 1, by have := NeZero.ne m; omega⟩
  rw [ZMod.val_neg_one]

omit [NeZero n] [NeZero t] in
theorem eq_neg_one' {m : ℕ} [NeZero m] (a : ZMod m) (h : a.val + 1 = m) : a = -1 := eq_neg_of_add_eq_zero_left (val_last a h)

def p0N (x : Tx n t) : Tx n t := (-1, x.2.1, x.2.2)
def p00 (x : Tx n t) : Tx n t := (0, x.2.1, x.2.2)
def p1N (x : Tx n t) : Tx n t := (x.1, -1, x.2.2)
def p10 (x : Tx n t) : Tx n t := (x.1, 0, x.2.2)
def p2N (x : Tx n t) : Tx n t := (x.1, x.2.1, -1)
def p20 (x : Tx n t) : Tx n t := (x.1, x.2.1, 0)

theorem dir0 (s : TSg) : Dir s 0 n (fun x : Tx n t => x.1.val) p0N p00 where
  lt x := ZMod.val_lt _
  step x h := by constructor <;> simp [es, p0N, val_add_one' _ h]
  last x h := by
    obtain ⟨a, b, c⟩ := x
    exact ⟨by simp [es, val_last _ h], by simp [p0N]; exact (eq_neg_one' _ h).symm⟩
  other j hj x := by
    obtain ⟨a, b, c⟩ := x
    fin_cases j <;> first | exact absurd rfl hj | (constructor <;> simp [es, p0N])
  zero x := by simp [p0N, p00, es]
  ref j hj x := by fin_cases j <;> first | exact absurd rfl hj | simp [Ar, p0N]
  one x h := by simp [Ar, h.ne]

theorem dir1 (s : TSg) : Dir s 1 n (fun x : Tx n t => x.2.1.val) p1N p10 where
  lt x := ZMod.val_lt _
  step x h := by constructor <;> simp [es, p1N, val_add_one' _ h]
  last x h := by
    obtain ⟨a, b, c⟩ := x
    exact ⟨by simp [es, val_last _ h], by simp [p1N]; exact (eq_neg_one' _ h).symm⟩
  other j hj x := by fin_cases j <;> first | exact absurd rfl hj | (constructor <;> simp [es, p1N])
  zero x := by simp [p1N, p10, es]
  ref j hj x := by fin_cases j <;> first | exact absurd rfl hj | simp [Ar, p1N]
  one x h := by simp [Ar, h.ne]

theorem dir2 (s : TSg) : Dir s 2 t (fun x : Tx n t => x.2.2.val) p2N p20 where
  lt x := ZMod.val_lt _
  step x h := by constructor <;> simp [es, p2N, val_add_one' _ h]
  last x h := by
    obtain ⟨a, b, c⟩ := x
    exact ⟨by simp [es, val_last _ h], by simp [p2N]; exact (eq_neg_one' _ h).symm⟩
  other j hj x := by fin_cases j <;> first | exact absurd rfl hj | (constructor <;> simp [es, p2N])
  zero x := by simp [p2N, p20, es]
  ref j hj x := by fin_cases j <;> first | exact absurd rfl hj | simp [Ar, p2N]
  one x h := by simp [Ar, h.ne]

end P4.Tor
