import P4Uniform.TFour
import Mathlib.Analysis.MeanInequalities

/-!
# Poincaré and fourth power inequalities for scalars on the torus

For a scalar field on `(ℤ/n)² × ℤ/t`, antiperiodic in the last direction or periodic with zero mean.
-/

open Finset

namespace P4.Tor

section line
variable {m : ℕ} [NeZero m]

/-- Poincaré for an antiperiodic function on a loop. -/
theorem anti_poin (g : ZMod m → ℝ) : ∑ x, g x ^ 2 ≤ (m : ℝ) ^ 2 * ∑ x, (sw x * g (x + 1) - g x) ^ 2 := by
  obtain ⟨X, hX⟩ : ∃ X, X = ∑ x, g x ^ 2 := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = ∑ x, (sw x * g (x + 1) - g x) ^ 2 := ⟨_, rfl⟩
  have X0 : 0 ≤ X := hX ▸ sum_nonneg fun _ _ => sq_nonneg _
  have E0 : 0 ≤ E := hE ▸ sum_nonneg fun _ _ => sq_nonneg _
  have c := Rv_cs (ι := Unit) sw fun _ => g
  simp only [univ_unique, sum_singleton] at c
  rw [← hX, ← hE] at c ⊢
  have s : 2 * X ≤ m * Rv sw g := by
    have := sum_le_sum fun x (_ : x ∈ (univ : Finset (ZMod m))) => anti_sup g x
    rw [← mul_sum, sum_const, card_univ, ZMod.card, nsmul_eq_mul, ← hX] at this; exact this
  have q : (2 * X) ^ 2 ≤ (m * Rv sw g) ^ 2 := pow_le_pow_left₀ (by linarith) s 2
  have k : X * X ≤ X * ((m : ℝ) ^ 2 * E) := by nlinarith [mul_le_mul_of_nonneg_left c (sq_nonneg (m : ℝ))]
  rcases X0.eq_or_lt with h | h
  · rw [← h]; positivity
  · exact le_of_mul_le_mul_left k h

/-- Difference of two values on a loop. -/
theorem line_diff (g : ZMod m → ℝ) (x y : ZMod m) : (g x - g y) ^ 2 ≤ m * ∑ x, (g (x + 1) - g x) ^ 2 := by
  have key : ∀ a b : ℕ, a ≤ b → b < m → |g (b : ZMod m) - g (a : ZMod m)| ≤ ∑ x, |g (x + 1) - g x| := fun a b hab hb => by
    refine (tele_abs (f := fun k : ℕ => g (k : ZMod m)) (r := fun k => |g ((k : ZMod m) + 1) - g (k : ZMod m)|) hab
      (fun k _ _ => by push_cast; exact le_rfl)).trans ?_
    rw [← sum_range_zmod]
    exact sum_le_sum_of_subset_of_nonneg (fun k hk => by rw [mem_Ico] at hk; rw [mem_range]; omega) fun _ _ _ => abs_nonneg _
  have h : |g x - g y| ≤ ∑ x, |g (x + 1) - g x| := by
    rcases le_total y.val x.val with h | h
    · have := key _ _ h (ZMod.val_lt x)
      rwa [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at this
    · have := key _ _ h (ZMod.val_lt y)
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at this
      rwa [abs_sub_comm]
  have c := sum_mul_sq_le_sq_mul_sq (univ : Finset (ZMod m)) (fun _ => (1 : ℝ)) fun x => |g (x + 1) - g x|
  simp only [one_mul, one_pow, sum_const, sq_abs, card_univ, ZMod.card, nsmul_eq_mul, mul_one] at c
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans c

/-- Fourth power on a square, no boundary condition. -/
theorem slice4 (g : ZMod m → ZMod m → ℝ) : ∑ a, ∑ b, g a b ^ 4 ≤ 2 * (∑ a, ∑ b, g a b ^ 2) ^ 2 / (m : ℝ) ^ 2
    + 4 * (∑ a, ∑ b, g a b ^ 2) * (∑ a, ∑ b, (g (a + 1) b - g a b) ^ 2 + ∑ a, ∑ b, (g a (b + 1) - g a b) ^ 2) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  obtain ⟨X, hX⟩ : ∃ X, X = ∑ a, ∑ b, g a b ^ 2 := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = ∑ b, Rv (fun _ => 1) fun a => g a b := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = ∑ a, Rv (fun _ => 1) (g a) := ⟨_, rfl⟩
  have sup : ∀ (h : ZMod m → ℝ) x, h x ^ 2 ≤ (∑ y, h y ^ 2) / m + Rv (fun _ => 1) h := fun h x => by
    have : ∑ _y : ZMod m, h x ^ 2 ≤ ∑ y, (h y ^ 2 + Rv (fun _ => 1) h) := sum_le_sum fun y _ => per_sup (fun _ => abs_one) h x y
    rw [sum_add_distrib, sum_const, sum_const, card_univ, ZMod.card, nsmul_eq_mul, nsmul_eq_mul] at this
    rw [div_add' _ _ _ hm.ne', le_div_iff₀ hm]; linarith
  have D : ∑ a, ∑ b, g a b ^ 4 ≤ (X / m + q) * (X / m + p) := by
    calc _ ≤ ∑ a, ∑ b, ((∑ y, g a y ^ 2) / m + Rv (fun _ => 1) (g a)) * ((∑ y, g y b ^ 2) / m + Rv (fun _ => 1) (fun a => g a b)) :=
          sum_le_sum fun a _ => sum_le_sum fun b _ => by
            rw [show g a b ^ 4 = g a b ^ 2 * g a b ^ 2 by ring]
            exact mul_le_mul (sup (g a) b) (sup (fun a => g a b) a) (sq_nonneg _) (add_nonneg (by positivity) (Rv_nonneg _ _))
      _ = _ := by
          simp only [← mul_sum, ← sum_mul, sum_add_distrib, ← sum_div]
          rw [← hp, ← hq, ← hX, sum_comm (f := fun b y => g y b ^ 2), ← hX]
  have P := Rv_cs (fun _ => 1) fun b a => g a b
  have Q := Rv_cs (fun _ => 1) g
  simp only [one_mul] at P Q
  rw [← hp, sum_comm (f := fun b a => g a b ^ 2), sum_comm (f := fun b a => (g (a + 1) b - g a b) ^ 2), ← hX] at P
  rw [← hq, ← hX] at Q
  rw [← hX]
  have e : 2 * X ^ 2 / (m : ℝ) ^ 2 = 2 * (X / m) ^ 2 := by rw [div_pow]; ring
  rw [e]
  nlinarith [sq_nonneg (X / m - q), sq_nonneg (X / m - p), sq_nonneg (p - q)]

end line

variable {n t : ℕ} [NeZero n] [NeZero t]

/-- Dirichlet sums of a scalar field, with a sign in the last direction. -/
noncomputable def E0 (f : Tx n t → ℝ) : ℝ := ∑ x, (f (x + es 0) - f x) ^ 2
noncomputable def E1 (f : Tx n t → ℝ) : ℝ := ∑ x, (f (x + es 1) - f x) ^ 2

theorem E0_nonneg (f : Tx n t → ℝ) : 0 ≤ E0 f := sum_nonneg fun _ _ => sq_nonneg _
theorem E1_nonneg (f : Tx n t → ℝ) : 0 ≤ E1 f := sum_nonneg fun _ _ => sq_nonneg _

omit [NeZero n] [NeZero t] in
theorem es0 (a b : ZMod n) (z : ZMod t) : ((a, b, z) : Tx n t) + es 0 = (a + 1, b, z) := by simp [es]
omit [NeZero n] [NeZero t] in
theorem es1 (a b : ZMod n) (z : ZMod t) : ((a, b, z) : Tx n t) + es 1 = (a, b + 1, z) := by simp [es]
omit [NeZero n] [NeZero t] in
theorem es2 (a b : ZMod n) (z : ZMod t) : ((a, b, z) : Tx n t) + es 2 = (a, b, z + 1) := by simp [es]

/-- Fourth power of a scalar field. -/
theorem scal4 (f : Tx n t → ℝ) : ∑ x, f x ^ 4 ≤ 2 * (∑ x, f x ^ 2) ^ 2 / (n : ℝ) ^ 2 + 4 * (∑ x, f x ^ 2) * (E0 f + E1 f) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨X, hX⟩ : ∃ X : ZMod t → ℝ, X = fun z => ∑ a, ∑ b, f (a, b, z) ^ 2 := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ZMod t → ℝ, E = fun z => ∑ a, ∑ b, (f (a + 1, b, z) - f (a, b, z)) ^ 2
      + ∑ a, ∑ b, (f (a, b + 1, z) - f (a, b, z)) ^ 2 := ⟨_, rfl⟩
  have X0 : ∀ z, 0 ≤ X z := fun z => hX ▸ sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have E0' : ∀ z, 0 ≤ E z := fun z => hE ▸ add_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  have e1 : ∑ x, f x ^ 2 = ∑ z, X z := by rw [sum_tx, hX]
  have e2 : E0 f + E1 f = ∑ z, E z := by
    unfold E0 E1
    rw [sum_tx, sum_tx, hE, ← sum_add_distrib]
    simp only [es0, es1]
  rw [e1, e2, sum_tx]
  calc _ ≤ ∑ z, (2 / (n : ℝ) ^ 2 * (X z * X z) + 4 * (X z * E z)) := sum_le_sum fun z _ => by
        have := slice4 fun a b => f (a, b, z)
        rw [hX, hE]; dsimp only
        refine this.trans (le_of_eq ?_); ring
    _ = 2 / (n : ℝ) ^ 2 * ∑ z, X z * X z + 4 * ∑ z, X z * E z := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ 2 / (n : ℝ) ^ 2 * ((∑ z, X z) * ∑ z, X z) + 4 * ((∑ z, X z) * ∑ z, E z) :=
        add_le_add (mul_le_mul_of_nonneg_left (sum_mul_le_mul X0 X0) (by positivity))
          (mul_le_mul_of_nonneg_left (sum_mul_le_mul X0 E0') (by norm_num))
    _ = _ := by ring

/-- Poincaré for a scalar field with zero mean. -/
theorem mean_poin {f : Tx n t → ℝ} (h0 : ∑ x, f x = 0) {L : ℝ} (hn : (n : ℝ) ≤ L) (ht : (t : ℝ) ≤ L) :
    ∑ x, f x ^ 2 ≤ 3 / 2 * L ^ 2 * (E0 f + E1 f + ∑ x, (f (x + es 2) - f x) ^ 2) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have t0 : (0 : ℝ) < t := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne t)
  obtain ⟨A, hA⟩ : ∃ A : ZMod n → ZMod t → ℝ, A = fun b c => ∑ u, (f (u + 1, b, c) - f (u, b, c)) ^ 2 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ZMod n → ZMod t → ℝ, B = fun a c => ∑ u, (f (a, u + 1, c) - f (a, u, c)) ^ 2 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ZMod n → ZMod n → ℝ, C = fun a b => ∑ u, (f (a, b, u + 1) - f (a, b, u)) ^ 2 := ⟨_, rfl⟩
  have eA : E0 f = ∑ b, ∑ c, A b c := by
    unfold E0; rw [Fintype.sum_prod_type, hA]; simp only [Fintype.sum_prod_type, es0]
    rw [sum_comm]; exact sum_congr rfl fun b _ => sum_comm
  have eB : E1 f = ∑ a, ∑ c, B a c := by
    unfold E1; rw [Fintype.sum_prod_type, hB]; simp only [Fintype.sum_prod_type, es1]
    exact sum_congr rfl fun b _ => sum_comm
  have eC : ∑ x, (f (x + es 2) - f x) ^ 2 = ∑ a, ∑ b, C a b := by
    rw [Fintype.sum_prod_type, hC]; simp only [Fintype.sum_prod_type, es2]
  obtain ⟨X, hX⟩ : ∃ X, X = ∑ x, f x ^ 2 := ⟨_, rfl⟩
  have l1 : ∑ x : Tx n t, ∑ y : Tx n t, (f x - f y) ^ 2 = 2 * ((n : ℝ) * n * t) * X := by
    have : ∀ x y : Tx n t, (f x - f y) ^ 2 = f x ^ 2 + f y ^ 2 - 2 * (f x * f y) := fun x y => by ring
    simp only [this, sum_sub_distrib, sum_add_distrib, ← mul_sum, h0, sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, ZMod.card, ← hX, mul_zero, sum_const_zero]
    push_cast; ring
  have l2 : ∑ x : Tx n t, ∑ y : Tx n t, (f x - f y) ^ 2 ≤ ∑ x : Tx n t, ∑ y : Tx n t,
      (3 * n * A x.2.1 x.2.2 + 3 * n * B y.1 x.2.2 + 3 * t * C y.1 y.2.1) := sum_le_sum fun x _ => sum_le_sum fun y _ => by
    obtain ⟨a, b, c⟩ := x
    obtain ⟨a', b', c'⟩ := y
    have h1 := line_diff (fun u => f (u, b, c)) a a'
    have h2 := line_diff (fun u => f (a', u, c)) b b'
    have h3 := line_diff (fun u => f (a', b', u)) c c'
    rw [hA, hB, hC]; dsimp only at h1 h2 h3 ⊢
    nlinarith [sq_nonneg ((f (a, b, c) - f (a', b, c)) - (f (a', b, c) - f (a', b', c))),
      sq_nonneg ((f (a, b, c) - f (a', b, c)) - (f (a', b', c) - f (a', b', c'))),
      sq_nonneg ((f (a', b, c) - f (a', b', c)) - (f (a', b', c) - f (a', b', c')))]
  have l3 : ∑ x : Tx n t, ∑ y : Tx n t, (3 * n * A x.2.1 x.2.2 + 3 * n * B y.1 x.2.2 + 3 * t * C y.1 y.2.1)
      = 3 * ((n : ℝ) * n * t) * (n ^ 2 * E0 f + n ^ 2 * E1 f + t ^ 2 * ∑ x, (f (x + es 2) - f x) ^ 2) := by
    rw [eA, eB, eC, sum_comm (f := fun a c => B a c)]
    simp only [Fintype.sum_prod_type, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul, ZMod.card]
    ring
  rw [l1, l3] at l2
  have N0 : 0 < (n : ℝ) * n * t := by positivity
  have k : 2 * X ≤ 3 * (n ^ 2 * E0 f + n ^ 2 * E1 f + t ^ 2 * ∑ x, (f (x + es 2) - f x) ^ 2) := by
    refine le_of_mul_le_mul_left ?_ N0; linarith
  have n2 : (n : ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ n0.le hn 2
  have t2 : (t : ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ t0.le ht 2
  have z : 0 ≤ ∑ x, (f (x + es 2) - f x) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [← hX]
  nlinarith [mul_le_mul_of_nonneg_right n2 (E0_nonneg f), mul_le_mul_of_nonneg_right n2 (E1_nonneg f), mul_le_mul_of_nonneg_right t2 z]

/-- Poincaré for a scalar field which is antiperiodic in the last direction. -/
theorem last_poin (f : Tx n t → ℝ) : ∑ x, f x ^ 2 ≤ (t : ℝ) ^ 2 * ∑ x, (sw x.2.2 * f (x + es 2) - f x) ^ 2 := by
  simp only [Fintype.sum_prod_type, es2]
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [mul_sum]
  exact sum_le_sum fun b _ => anti_poin fun u => f (a, b, u)

end P4.Tor
