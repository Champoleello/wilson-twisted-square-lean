import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Ladyzhenskaya's inequality on a square with one antiperiodic direction

For `g` on `(ℤ/n)²`, antiperiodic in one direction and with any signs in the other,
`∑ g⁴ ≤ 2 ∑ g² (∑ |D₁ g|² + ∑ |D₂ g|²)`, with no dependence on `n`.
-/

open Finset

namespace P4
variable {n : ℕ} [NeZero n]

theorem sum_range_zmod (F : ZMod n → ℝ) : ∑ k ∈ range n, F (k : ZMod n) = ∑ x, F x := by
  refine sum_bij' (fun k _ => (k : ZMod n)) (fun x _ => x.val) (fun _ _ => mem_univ _)
    (fun x _ => mem_range.2 (ZMod.val_lt x)) (fun k hk => ZMod.val_cast_of_lt (mem_range.1 hk))
    (fun x _ => ZMod.natCast_zmod_val x) (fun _ _ => rfl)

theorem tele_abs {f r : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b) (h : ∀ k, a ≤ k → k < b → |f (k + 1) - f k| ≤ r k) :
    |f b - f a| ≤ ∑ k ∈ Ico a b, r k := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [sum_Ico_succ_top hb]
    have := ih fun k h1 h2 => h k h1 (by omega)
    have := h b hb (by omega)
    have := abs_add_le (f (b + 1) - f b) (f b - f a)
    rw [sub_add_sub_cancel] at this
    linarith

/-- Total variation of the square along a loop with signs. -/
def Rv (σ g : ZMod n → ℝ) : ℝ := ∑ x, (|g (x + 1)| + |g x|) * |σ x * g (x + 1) - g x|

theorem Rv_nonneg (σ g : ZMod n → ℝ) : 0 ≤ Rv σ g := sum_nonneg fun _ _ => by positivity

theorem sq_step {s u w : ℝ} (hs : |s| = 1) : |u ^ 2 - w ^ 2| ≤ (|u| + |w|) * |s * u - w| := by
  have a : u ^ 2 - w ^ 2 = (|u| - |w|) * (|u| + |w|) := by nlinarith [sq_abs u, sq_abs w]
  have b : |(|u| - |w|)| ≤ |s * u - w| := by
    have := abs_abs_sub_abs_le (s * u) w
    rwa [abs_mul, hs, one_mul] at this
  rw [a, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ |u| + |w|), mul_comm]
  exact mul_le_mul_of_nonneg_left b (by positivity)

theorem per_sup {σ : ZMod n → ℝ} (hσ : ∀ x, |σ x| = 1) (g : ZMod n → ℝ) (x y : ZMod n) : g x ^ 2 ≤ g y ^ 2 + Rv σ g := by
  have key : ∀ a b : ℕ, a ≤ b → b < n → |g (b : ZMod n) ^ 2 - g (a : ZMod n) ^ 2| ≤ Rv σ g := fun a b hab hb => by
    have t := tele_abs (f := fun k : ℕ => g (k : ZMod n) ^ 2)
      (r := fun k => (|g ((k : ZMod n) + 1)| + |g (k : ZMod n)|) * |σ (k : ZMod n) * g ((k : ZMod n) + 1) - g (k : ZMod n)|) hab
      (fun k _ _ => by push_cast; exact sq_step (hσ _))
    refine t.trans ?_
    unfold Rv
    rw [← sum_range_zmod]
    exact sum_le_sum_of_subset_of_nonneg (fun k hk => by rw [mem_Ico] at hk; rw [mem_range]; omega) fun _ _ _ => by positivity
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  rcases le_total y.val x.val with h | h
  · have := key _ _ h hx
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at this
    linarith [(abs_le.1 this).2]
  · have := key _ _ h hy
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at this
    linarith [(abs_le.1 this).1]

/-- The sign of an antiperiodic direction: `-1` on the last link. -/
def sw (x : ZMod n) : ℝ := if x.val + 1 = n then -1 else 1

omit [NeZero n] in
theorem sw_abs (x : ZMod n) : |sw x| = 1 := by unfold sw; split_ifs <;> simp

theorem mul_abs_step (u w : ℝ) : |(u * |u| - w * |w|)| ≤ (|u| + |w|) * |u - w| := by
  rcases abs_cases u with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases abs_cases w with ⟨b, _⟩ | ⟨b, _⟩ <;>
    rcases abs_cases (u - w) with ⟨c, _⟩ | ⟨c, _⟩ <;> rw [a, b, c, abs_le] <;> constructor <;> nlinarith

theorem anti_sup (g : ZMod n → ℝ) (x : ZMod n) : 2 * g x ^ 2 ≤ Rv sw g := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨N, hN⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : ℕ → ℝ, φ = fun k : ℕ => g (k : ZMod n) * |g (k : ZMod n)| := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℝ, r = fun k : ℕ => (|g ((k : ZMod n) + 1)| + |g (k : ZMod n)|) * |sw (k : ZMod n) * g ((k : ZMod n) + 1) - g (k : ZMod n)| :=
    ⟨_, rfl⟩
  have R : Rv sw g = ∑ k ∈ range n, r k := by
    unfold Rv; rw [← sum_range_zmod, hr]
  have st : ∀ k, k < N → |φ (k + 1) - φ k| ≤ r k := fun k hk => by
    have : sw (k : ZMod n) = 1 := by
      unfold sw; rw [ZMod.val_cast_of_lt (by omega), if_neg (by omega)]
    rw [hφ, hr]; dsimp only
    rw [this, one_mul]; push_cast
    exact mul_abs_step _ _
  have en : |-φ 0 - φ N| ≤ r N := by
    have a : sw (N : ZMod n) = -1 := by
      unfold sw; rw [ZMod.val_cast_of_lt (by omega), if_pos hN.symm]
    have b : ((N : ZMod n) + 1) = 0 := by
      have : ((N + 1 : ℕ) : ZMod n) = 0 := by rw [← hN]; exact ZMod.natCast_self n
      push_cast at this; exact this
    rw [hφ, hr]; dsimp only
    rw [a, b, Nat.cast_zero]
    have := mul_abs_step (-g 0) (g (N : ZMod n))
    rw [abs_neg] at this
    simpa using this
  have hx := ZMod.val_lt x
  obtain ⟨a, ha⟩ : ∃ a, a = x.val := ⟨_, rfl⟩
  rw [← ha] at hx
  have xa : x = (a : ZMod n) := by rw [ha, ZMod.natCast_zmod_val]
  have t1 := tele_abs (Nat.zero_le a) fun k _ h2 => st k (by omega)
  have t2 := tele_abs (show a ≤ N by omega) fun k _ h2 => st k h2
  have S : ∑ k ∈ range n, r k = ∑ k ∈ Ico 0 a, r k + ∑ k ∈ Ico a N, r k + r N := by
    rw [sum_Ico_consecutive _ (Nat.zero_le a) (show a ≤ N by omega), hN, sum_range_succ, range_eq_Ico]
  have e : g x ^ 2 = |φ a| := by
    rw [hφ, xa]; dsimp only
    rw [abs_mul, abs_abs, ← sq, sq_abs]
  rw [R, S, e]
  have q := abs_add_le (φ a - φ 0) (-(φ N - φ a))
  have q' := abs_sub_le (φ a - φ 0 + -(φ N - φ a)) (-φ 0 - φ N) 0
  have : (2 : ℝ) * |φ a| = |(φ a - φ 0 + -(φ N - φ a)) - (-φ 0 - φ N)| := by
    rw [show φ a - φ 0 + -(φ N - φ a) - (-φ 0 - φ N) = 2 * φ a by ring, abs_mul, abs_two]
  rw [this]
  rw [abs_neg] at q
  have := abs_sub (φ a - φ 0 + -(φ N - φ a)) (-φ 0 - φ N)
  linarith

theorem sum_shift (F : ZMod n → ℝ) : ∑ x, F (x + 1) = ∑ x, F x := Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) F

/-- Cauchy-Schwarz for the loop variations. -/
theorem Rv_cs {ι : Type*} [Fintype ι] (σ : ZMod n → ℝ) (g : ι → ZMod n → ℝ) :
    (∑ i, Rv σ (g i)) ^ 2 ≤ 4 * (∑ i, ∑ x, g i x ^ 2) * ∑ i, ∑ x, (σ x * g i (x + 1) - g i x) ^ 2 := by
  unfold Rv
  simp only [← Fintype.sum_prod_type']
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  simp only [sq_abs]
  refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _)
  calc _ ≤ ∑ p : ι × ZMod n, (2 * g p.1 (p.2 + 1) ^ 2 + 2 * g p.1 p.2 ^ 2) := sum_le_sum fun p _ => by
        nlinarith [sq_nonneg (|g p.1 (p.2 + 1)| - |g p.1 p.2|), sq_abs (g p.1 (p.2 + 1)), sq_abs (g p.1 p.2)]
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, Fintype.sum_prod_type, Fintype.sum_prod_type]
      have : ∀ i, ∑ x, g i (x + 1) ^ 2 = ∑ x, g i x ^ 2 := fun i => sum_shift fun x => g i x ^ 2
      simp only [this]
      ring

/-- **Ladyzhenskaya** with one antiperiodic direction. -/
theorem lady (τ : ZMod n → ℝ) (hτ : ∀ x, |τ x| = 1) (g : ZMod n → ZMod n → ℝ) :
    ∑ a, ∑ b, g a b ^ 4 ≤ 2 * (∑ a, ∑ b, g a b ^ 2)
      * (∑ a, ∑ b, (sw a * g (a + 1) b - g a b) ^ 2 + ∑ a, ∑ b, (τ b * g a (b + 1) - g a b) ^ 2) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨p, hp⟩ : ∃ p, p = ∑ b, Rv sw fun a => g a b := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = ∑ a, Rv τ (g a) := ⟨_, rfl⟩
  have p0 : 0 ≤ p := hp ▸ sum_nonneg fun _ _ => Rv_nonneg _ _
  have q0 : 0 ≤ q := hq ▸ sum_nonneg fun _ _ => Rv_nonneg _ _
  have A : ∀ a b, g a b ^ 2 ≤ Rv sw (fun a => g a b) / 2 := fun a b => by linarith [anti_sup (fun a => g a b) a]
  have av : ∀ a, (n : ℝ) * ∑ b, g a b ^ 4 ≤ n * ∑ b, g a b ^ 4 := fun a => le_rfl
  have B : ∀ a b, g a b ^ 2 ≤ (∑ y, g a y ^ 2) / n + Rv τ (g a) := fun a b => by
    have : ∑ _y : ZMod n, g a b ^ 2 ≤ ∑ y, (g a y ^ 2 + Rv τ (g a)) := sum_le_sum fun y _ => per_sup hτ (g a) b y
    rw [sum_add_distrib, sum_const, sum_const, card_univ, ZMod.card, nsmul_eq_mul, nsmul_eq_mul] at this
    rw [div_add' _ _ _ hn.ne', le_div_iff₀ hn]; linarith
  have C : ∑ a, ∑ b, g a b ^ 2 ≤ n * (p / 2) := by
    calc _ ≤ ∑ _a : ZMod n, ∑ b, Rv sw (fun a => g a b) / 2 := sum_le_sum fun a _ => sum_le_sum fun b _ => A a b
      _ = _ := by rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, ← sum_div, hp]
  have D : ∑ a, ∑ b, g a b ^ 4 ≤ (p / 2 + q) * (p / 2) := by
    calc _ ≤ ∑ a, ∑ b, ((∑ y, g a y ^ 2) / n + Rv τ (g a)) * (Rv sw (fun a => g a b) / 2) :=
          sum_le_sum fun a _ => sum_le_sum fun b _ => by
            rw [show g a b ^ 4 = g a b ^ 2 * g a b ^ 2 by ring]
            exact mul_le_mul (B a b) (A a b) (sq_nonneg _) (add_nonneg (by positivity) (Rv_nonneg _ _))
      _ = ((∑ a, ∑ y, g a y ^ 2) / n + q) * (p / 2) := by
          simp only [← mul_sum, ← sum_mul, sum_add_distrib, ← sum_div]
          rw [← hp, ← hq]
      _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add ((div_le_iff₀ hn).2 (by linarith)) le_rfl) (by positivity)
  have P := Rv_cs sw fun b a => g a b
  have Q := Rv_cs τ g
  rw [← hp, sum_comm (f := fun b a => g a b ^ 2), sum_comm (f := fun b a => (sw a * g (a + 1) b - g a b) ^ 2)] at P
  rw [← hq] at Q
  have z1 : 0 ≤ (∑ a, ∑ b, g a b ^ 2) * ∑ a, ∑ b, (τ b * g a (b + 1) - g a b) ^ 2 :=
    mul_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  nlinarith [sq_nonneg (p - q)]

end P4
