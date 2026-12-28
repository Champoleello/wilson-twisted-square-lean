import P4Uniform.GSob
import P4Uniform.VAdm

/-!
# Sobolev inequalities on the twisted torus, colour by colour

Each colour is a scalar field with a sign at the wrap in at least one direction, so there is no constant mode and the
gradient controls `sup |φ|`, `∑ φ⁴ / n` and `∑ φ² / n²`.
-/

open Quaternion Finset

namespace P4.Tor

section circle
variable {m : ℕ} [NeZero m]

/-- One dimensional bound on a circle with signs. -/
theorem circ_four {σ : ZMod m → ℝ} (hσ : ∀ x, |σ x| = 1) (g : ZMod m → ℝ) (i : ZMod m) :
    g i ^ 4 ≤ 9 * (√(∑ k, (σ k * g (k + 1) - g k) ^ 2 + (∑ k, g k ^ 2) / (m : ℝ) ^ 2) * √(∑ k, g k ^ 6)) := by
  have six : ∀ x : ℝ, 0 ≤ x ^ 6 := fun x => by positivity
  have np : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have s4 : ∀ x, σ x ^ 4 = 1 := fun x => by
    have : σ x ^ 4 = (|σ x| ^ 2) ^ 2 := by rw [sq_abs]; ring
    rw [this, hσ]; norm_num
  have s6 : ∀ x, σ x ^ 6 = 1 := fun x => by
    have : σ x ^ 6 = (|σ x| ^ 2) ^ 3 := by rw [sq_abs]; ring
    rw [this, hσ]; norm_num
  obtain ⟨V, hV⟩ : ∃ V, V = ∑ k : ZMod m, |g (k + 1) ^ 4 - g k ^ 4| := ⟨_, rfl⟩
  have key : ∀ a b : ℕ, a ≤ b → b < m → |g (b : ZMod m) ^ 4 - g (a : ZMod m) ^ 4| ≤ V := fun a b hab hb => by
    refine (tele_abs (f := fun k : ℕ => g (k : ZMod m) ^ 4) (r := fun k => |g ((k : ZMod m) + 1) ^ 4 - g (k : ZMod m) ^ 4|) hab
      (fun k _ _ => by push_cast; exact le_rfl)).trans ?_
    rw [hV, ← sum_range_zmod]
    exact sum_le_sum_of_subset_of_nonneg (fun k hk => by rw [mem_Ico] at hk; rw [mem_range]; omega) fun _ _ _ => abs_nonneg _
  have h1 : ∀ j, g i ^ 4 ≤ g j ^ 4 + V := fun j => by
    rcases le_total j.val i.val with h | h
    · have := key _ _ h (ZMod.val_lt i)
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at this
      linarith [(abs_le.1 this).2]
    · have := key _ _ h (ZMod.val_lt j)
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at this
      linarith [(abs_le.1 this).1]
  have h2 := sum_le_sum fun j (_ : j ∈ (univ : Finset (ZMod m))) => h1 j
  rw [sum_add_distrib] at h2
  simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul] at h2
  have h3 : ∑ j, g j ^ 4 ≤ √(∑ k, g k ^ 2) * √(∑ k, g k ^ 6) := by
    refine le_trans (le_of_eq ?_) (sum_sqrt_mul _ (fun _ => sq_nonneg _) fun _ => six _)
    refine sum_congr rfl fun j _ => ?_
    rw [← Real.sqrt_mul (sq_nonneg _), show g j ^ 2 * g j ^ 6 = (g j ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have h4 : V ≤ 6 * (√(∑ k, (σ k * g (k + 1) - g k) ^ 2) * √(∑ k, g k ^ 6)) := by
    rw [hV]
    calc _ ≤ ∑ k : ZMod m, √((σ k * g (k + 1) - g k) ^ 2) * √(16 * (g (k + 1) ^ 6 + g k ^ 6)) := sum_le_sum fun k _ => by
          have := four_diff (σ k * g (k + 1)) (g k)
          rwa [mul_pow, mul_pow, s4, s6, one_mul, one_mul] at this
      _ ≤ √(∑ k, (σ k * g (k + 1) - g k) ^ 2) * √(∑ k : ZMod m, 16 * (g (k + 1) ^ 6 + g k ^ 6)) :=
          sum_sqrt_mul _ (fun _ => sq_nonneg _) fun k => by have := six (g (k + 1)); have := six (g k); positivity
      _ ≤ √(∑ k, (σ k * g (k + 1) - g k) ^ 2) * (6 * √(∑ k, g k ^ 6)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
          rw [← mul_sum, sum_add_distrib, sum_shift fun k => g k ^ 6]
          refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
          rw [mul_pow, Real.sq_sqrt (sum_nonneg fun _ _ => six _)]
          have : 0 ≤ ∑ k, g k ^ 6 := sum_nonneg fun _ _ => six _
          linarith
      _ = _ := by ring
  obtain ⟨a, ha⟩ : ∃ a, a = ∑ k, (σ k * g (k + 1) - g k) ^ 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ∑ k, g k ^ 2 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = √(∑ k, g k ^ 6) := ⟨_, rfl⟩
  rw [← ha, ← hG] at h4; rw [← hb, ← hG] at h3; rw [← ha, ← hb, ← hG]
  have a0 : 0 ≤ a := by rw [ha]; positivity
  have b0 : 0 ≤ b := by rw [hb]; positivity
  have G0 : 0 ≤ G := by rw [hG]; positivity
  have s1 : √a ≤ √(a + b / (m : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith [div_nonneg b0 (sq_nonneg (m : ℝ))])
  have s2 : √b / (m : ℝ) ≤ √(a + b / (m : ℝ) ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, Real.sq_sqrt b0]; linarith
  have h5 : g i ^ 4 ≤ √b / (m : ℝ) * G + V := by
    rw [div_mul_eq_mul_div]
    have : g i ^ 4 * (m : ℝ) ≤ √b * G + V * (m : ℝ) := by linarith
    rw [← sub_le_iff_le_add, le_div_iff₀ np]; linarith
  have r1 := mul_le_mul_of_nonneg_right s1 G0
  have r2 := mul_le_mul_of_nonneg_right s2 G0
  have : 0 ≤ √(a + b / (m : ℝ) ^ 2) * G := by positivity
  linarith

end circle

variable {n t : ℕ} [NeZero n] [NeZero t]

/-- Sign of the colour `c` when moving in direction `i`. -/
def sc (i c : Fin 3) (x : Tx n t) : ℝ :=
  (![if c = 0 then 1 else sw x.1, if c = 1 then 1 else sw x.2.1, 1] : Fin 3 → ℝ) i

theorem sc_abs (i c : Fin 3) (x : Tx n t) : |sc i c x| = 1 := by
  fin_cases i <;> simp only [sc, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;> (try split_ifs) <;> first | exact abs_one | exact sw_abs _

theorem sc_sq (i c : Fin 3) (x : Tx n t) : sc i c x ^ 2 = 1 := by rw [← sq_abs, sc_abs, one_pow]

/-- Covariant difference of a scalar field of colour `c`. -/
def Dc (i c : Fin 3) (φ : Tx n t → ℝ) (x : Tx n t) : ℝ := sc i c x * φ (x + es i) - φ x

/-- Energy of a scalar field of colour `c`. -/
def Ec (c : Fin 3) (φ : Tx n t → ℝ) : ℝ := ∑ i, ∑ x, Dc i c φ x ^ 2

theorem Ec_nonneg (c : Fin 3) (φ : Tx n t → ℝ) : 0 ≤ Ec c φ := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem Ec_eq (c : Fin 3) (φ : Tx n t → ℝ) : Ec c φ = ∑ b, ∑ z, ∑ a, Dc 0 c φ (a, b, z) ^ 2 + ∑ a, ∑ z, ∑ b, Dc 1 c φ (a, b, z) ^ 2
    + ∑ a, ∑ b, ∑ z, Dc 2 c φ (a, b, z) ^ 2 := by
  unfold Ec; rw [Fin.sum_univ_three]; simp only [Fintype.sum_prod_type]
  congr 2
  · rw [sum_comm]; exact sum_congr rfl fun b _ => sum_comm
  · exact sum_congr rfl fun b _ => sum_comm

/-- Poincaré for one colour. -/
theorem c_two (c : Fin 3) (φ : Tx n t → ℝ) : ∑ x, φ x ^ 2 ≤ (n : ℝ) ^ 2 * Ec c φ := by
  rw [Ec_eq]
  have p2 : 0 ≤ ∑ a, ∑ b, ∑ z, Dc 2 c φ (a, b, z) ^ 2 := by positivity
  have p1 : 0 ≤ ∑ a, ∑ z, ∑ b, Dc 1 c φ (a, b, z) ^ 2 := by positivity
  have p0 : 0 ≤ ∑ b, ∑ z, ∑ a, Dc 0 c φ (a, b, z) ^ 2 := by positivity
  have n2 : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
  by_cases h : c = 0
  · have : ∑ x, φ x ^ 2 ≤ (n : ℝ) ^ 2 * ∑ a, ∑ z, ∑ b, Dc 1 c φ (a, b, z) ^ 2 := by
      rw [Fintype.sum_prod_type]; simp only [Fintype.sum_prod_type]
      rw [mul_sum]
      refine sum_le_sum fun a _ => ?_
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun z _ => (anti_poin fun b => φ (a, b, z)).trans (le_of_eq ?_)
      congr 1; refine sum_congr rfl fun b _ => ?_
      unfold Dc; rw [es1]; simp [sc, h]
    nlinarith [mul_nonneg n2 p2, mul_nonneg n2 p0]
  · have : ∑ x, φ x ^ 2 ≤ (n : ℝ) ^ 2 * ∑ b, ∑ z, ∑ a, Dc 0 c φ (a, b, z) ^ 2 := by
      rw [Fintype.sum_prod_type, sum_comm, Fintype.sum_prod_type, mul_sum]
      refine sum_le_sum fun b _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun z _ => (anti_poin fun a => φ (a, b, z)).trans (le_of_eq ?_)
      congr 1; refine sum_congr rfl fun a _ => ?_
      unfold Dc; rw [es0]; simp [sc, h]
    nlinarith [mul_nonneg n2 p2, mul_nonneg n2 p1]

set_option maxHeartbeats 1000000 in
/-- **Sobolev for one colour.** -/
theorem c_six (hnt : n ≤ t) (c : Fin 3) (φ : Tx n t → ℝ) : ∑ x, φ x ^ 6 ≤ 9 ^ 6 * 8 * Ec c φ ^ 3 := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have nt : (n : ℝ) ≤ t := by exact_mod_cast hnt
  have S := sob_abstract (f := fun a b z => φ (a, b, z)) (k := 9) (by norm_num)
    (N1 := fun b z => ∑ a, Dc 0 c φ (a, b, z) ^ 2 + (∑ a, φ (a, b, z) ^ 2) / (n : ℝ) ^ 2)
    (N2 := fun a z => ∑ b, Dc 1 c φ (a, b, z) ^ 2 + (∑ b, φ (a, b, z) ^ 2) / (n : ℝ) ^ 2)
    (N3 := fun a b => ∑ z, Dc 2 c φ (a, b, z) ^ 2 + (∑ z, φ (a, b, z) ^ 2) / (t : ℝ) ^ 2)
    (fun _ _ => by positivity) (fun _ _ => by positivity) (fun _ _ => by positivity)
    (fun a b z => by
      have := circ_four (σ := fun a => sc 0 c ((a, b, z) : Tx n t)) (fun a => sc_abs _ _ _) (fun a => φ (a, b, z)) a
      simpa only [Dc, es0] using this)
    (fun a b z => by
      have := circ_four (σ := fun b => sc 1 c ((a, b, z) : Tx n t)) (fun a => sc_abs _ _ _) (fun b => φ (a, b, z)) b
      simpa only [Dc, es1] using this)
    (fun a b z => by
      have := circ_four (σ := fun z => sc 2 c ((a, b, z) : Tx n t)) (fun a => sc_abs _ _ _) (fun z => φ (a, b, z)) z
      simpa only [Dc, es2] using this)
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ a, ∑ b, ∑ z, φ (a, b, z) ^ 2 := ⟨_, rfl⟩
  have A2 := c_two c φ
  have E := Ec_eq c φ
  rw [Fintype.sum_prod_type] at A2; simp only [Fintype.sum_prod_type] at A2; rw [← hA] at A2
  rw [Fintype.sum_prod_type]; simp only [Fintype.sum_prod_type]
  refine S.trans ?_
  simp only [sum_add_distrib, ← sum_div]
  have e1 : ∑ b, ∑ z, ∑ a, φ (a, b, z) ^ 2 = A := by
    rw [hA, sum_congr rfl fun j _ => sum_comm]; exact sum_comm
  have e2 : ∑ a, ∑ z, ∑ b, φ (a, b, z) ^ 2 = A := by rw [hA]; exact sum_congr rfl fun i _ => sum_comm
  rw [e1, e2, ← hA, mul_assoc (9 ^ 6 : ℝ) 8]
  refine mul_le_mul_of_nonneg_left ?_ (show (0 : ℝ) ≤ 9 ^ 6 by norm_num)
  obtain ⟨D0, d0⟩ : ∃ D, D = ∑ b, ∑ z, ∑ a, Dc 0 c φ (a, b, z) ^ 2 := ⟨_, rfl⟩
  obtain ⟨D1, d1⟩ : ∃ D, D = ∑ a, ∑ z, ∑ b, Dc 1 c φ (a, b, z) ^ 2 := ⟨_, rfl⟩
  obtain ⟨D2, d2⟩ : ∃ D, D = ∑ a, ∑ b, ∑ z, Dc 2 c φ (a, b, z) ^ 2 := ⟨_, rfl⟩
  have p0 : 0 ≤ D0 := by rw [d0]; positivity
  have p1 : 0 ≤ D1 := by rw [d1]; positivity
  have p2 : 0 ≤ D2 := by rw [d2]; positivity
  have pA : 0 ≤ A := by rw [hA]; positivity
  rw [← d0, ← d1, ← d2] at E ⊢
  have l3 : A / (n : ℝ) ^ 2 ≤ Ec c φ := by rw [div_le_iff₀ (by positivity)]; linarith
  have l4 : A / (t : ℝ) ^ 2 ≤ Ec c φ := le_trans (div_le_div_of_nonneg_left pA (by positivity) (pow_le_pow_left₀ n0.le nt 2)) l3
  have q := div_nonneg pA (sq_nonneg (n : ℝ))
  have q' := div_nonneg pA (sq_nonneg (t : ℝ))
  obtain ⟨N, hN⟩ : ∃ N, N = Ec c φ := ⟨_, rfl⟩
  rw [← hN] at E l3 l4 ⊢
  calc _ ≤ (2 * N) * (2 * N) * (2 * N) :=
        mul_le_mul (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)) (by linarith) (by linarith) (by nlinarith)
    _ = _ := by ring

theorem c_sup (hnt : n ≤ t) (c : Fin 3) (φ : Tx n t → ℝ) (x : Tx n t) : φ x ^ 2 ≤ 162 * Ec c φ := by
  have a := (single_le_sum (f := fun x => φ x ^ 6) (fun _ _ => by positivity) (mem_univ x)).trans (c_six hnt c φ)
  refine le_of_pow_le_pow_left₀ three_ne_zero (mul_nonneg (by norm_num) (Ec_nonneg c φ)) ?_
  calc (φ x ^ 2) ^ 3 = φ x ^ 6 := by ring
    _ ≤ _ := a
    _ = _ := by ring

theorem c_four (hnt : n ≤ t) (c : Fin 3) (φ : Tx n t → ℝ) : ∑ x, φ x ^ 4 ≤ 3 ^ 8 * n * Ec c φ ^ 2 := by
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun v => φ v) fun v => φ v ^ 3
  have e1 : ∑ v, φ v * φ v ^ 3 = ∑ v, φ v ^ 4 := sum_congr rfl fun _ _ => by ring
  have e2 : ∑ v, (φ v ^ 3) ^ 2 = ∑ v, φ v ^ 6 := sum_congr rfl fun _ _ => by ring
  rw [e1, e2] at cs
  have E0 := Ec_nonneg c φ
  refine abs_le_of_sq_le_sq' (cs.trans ?_) (by positivity) |>.2
  calc _ ≤ ((n : ℝ) ^ 2 * Ec c φ) * (9 ^ 6 * 8 * Ec c φ ^ 3) := mul_le_mul (c_two c φ) (c_six hnt c φ) (sum_nonneg fun _ _ => by positivity) (by positivity)
    _ = 9 ^ 6 * 8 * ((n : ℝ) ^ 2 * Ec c φ ^ 4) := by ring
    _ ≤ (3 ^ 8) ^ 2 * ((n : ℝ) ^ 2 * Ec c φ ^ 4) := by gcongr; norm_num
    _ = _ := by ring

end P4.Tor
