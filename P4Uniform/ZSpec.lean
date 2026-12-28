import P4Uniform.ZThm
import P4Uniform.KernelOp
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Final theorems: the spectrum of the twisted transfer operator in three dimensions

Everything here is at finite lattice spacing, for a spatial torus of side `n` with twist and `β ≥ C n⁵`.
-/

open Finset MeasureTheory
set_option linter.unusedSectionVars false

namespace P4.Tor

/-- The Hilbert space of one time slice. -/
noncomputable abbrev HS (ν : Measure SU2) (n : ℕ) [NeZero n] [IsProbabilityMeasure ν] := MeasureTheory.Lp ℝ 2 (hp ν (Fin 2 × Sx n))

/-- `T` is the transfer operator: the integral operator with kernel `tk`. -/
def IsTr (ν : Measure SU2) [IsProbabilityMeasure ν] (n : ℕ) [NeZero n] (β : ℝ) (T : HS ν n →L[ℝ] HS ν n) : Prop :=
  ∀ f : HS ν n, T f =ᵐ[hp ν (Fin 2 × Sx n)] fun V => ∫ V', tk ν β V V' * f V' ∂hp ν (Fin 2 × Sx n)

/-- The transfer operator exists and has a Hilbert basis of eigenvectors. -/
theorem exists_tr (ν : Measure SU2) [ν.IsHaarMeasure] [IsProbabilityMeasure ν] (n : ℕ) [NeZero n] (β : ℝ) :
    ∃ T : HS ν n →L[ℝ] HS ν n, IsTr ν n β T ∧ ∃ (ι : Type) (b : HilbertBasis ι ℝ (HS ν n)) (l : ι → ℝ), ∀ i, T (b i) = l i • b i := by
  obtain ⟨T, c, s, ae⟩ := (TK ν β).exists_T (hp ν (Fin 2 × Sx n))
  obtain ⟨ι, b, l, h⟩ := eig_basis c s
  exact ⟨T, ae, ι, b, l, h⟩

/-- **Spectrum of the transfer operator, uniformly for `β ≥ C n⁵`.** For every energy `x ≥ 0` that is not a free level there are `C` and `N` such that,
for all `n ≥ N` and `β ≥ C n⁵`, the transfer operator has a simple positive largest eigenvalue `λ₀`, and the number of eigenvalues with
`|λ| ≥ λ₀ e^{-x/n}` is the number of free levels `E ≤ x`; all of them are positive. -/
theorem spectrum (ν : Measure SU2) [ν.IsHaarMeasure] [IsProbabilityMeasure ν] {x : ℝ} (x0 : 0 ≤ x) (hx : ∀ a, Ea a ≠ x) :
    ∃ (C : ℝ) (N : ℕ), 1 ≤ C ∧ ∀ (n : ℕ) [NeZero n], N ≤ n → ∀ β : ℝ, C * (n : ℝ) ^ 5 ≤ β →
    ∀ T : HS ν n →L[ℝ] HS ν n, IsTr ν n β T → ∀ (ι : Type) (b : HilbertBasis ι ℝ (HS ν n)) (l : ι → ℝ), (∀ i, T (b i) = l i • b i) →
      ∃ i0, 0 < l i0 ∧ (∀ i, i ≠ i0 → |l i| < l i0) ∧ {i | l i0 * Real.exp (-(x / n)) ≤ |l i|}.Finite ∧ {i | l i0 * Real.exp (-(x / n)) ≤ |l i|}.ncard = {a | Ea a ≤ x}.ncard ∧
        ∀ i, l i0 * Real.exp (-(x / n)) ≤ |l i| → 0 < l i := by
  obtain ⟨C, N, C1, H⟩ := levels_abs ν x0 hx
  refine ⟨C, N, C1, fun n _ hn β hβ T hT ι b l hb => ?_⟩
  refine H n hn β hβ (fun m => ∫ x, ∫ y, kp (hp ν (Fin 2 × Sx n)) (TK ν β) m x y * (TK ν β).k y x ∂hp ν (Fin 2 × Sx n) ∂hp ν (Fin 2 × Sx n)) (fun m => ?_) (fun m => ?_) ι l
    fun m => trace_formula (hp ν (Fin 2 × Sx n)) (TK ν β) hT b hb m
  · rw [Zp_chain]; exact (closed_chain (hp ν (Fin 2 × Sx n)) (TK ν β) m).symm
  · exact integral_nonneg fun x => integral_nonneg fun y => mul_nonneg (kp_pos _ _ m x y) ((TK ν β).pos y x).le

/-- The four lowest momenta. -/
def Q4 : Finset QQm := {(0, 0, 0), (0, 0, -1), (1, 0, 0), (1, -1, 0)}

theorem Q4_card : Q4.card = 4 := by decide

theorem int_sq_ge {k : ℤ} (h : k ≠ 0) : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
  have : 1 ≤ k ^ 2 := by have := Int.one_le_abs h; rw [← sq_abs]; nlinarith
  exact_mod_cast this

theorem half_big {k : ℤ} (h0 : k ≠ 0) (h1 : k ≠ -1) : (2 : ℝ) ≤ ((k : ℝ) + 1 / 2) ^ 2 := by
  rcases lt_or_ge k 0 with h | h
  · have : (k : ℝ) ≤ -2 := by exact_mod_cast (by omega : k ≤ -2)
    nlinarith
  · have : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    nlinarith

/-- The one quantum energies: `π` four times, then at least `√2 π`. -/
theorem en_cases (q : QQm) : (q ∈ Q4 ∧ en q = Real.pi) ∨ √2 * Real.pi ≤ en q := by
  have p := Real.pi_pos
  have A : ∀ q, qs q = 1 / 4 → en q = Real.pi := fun q h => by
    unfold en; rw [h, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring
  have B : ∀ q, 1 / 2 ≤ qs q → √2 * Real.pi ≤ en q := fun q h => by
    have : √2 / 2 ≤ √(qs q) := Real.le_sqrt_of_sq_le (by rw [div_pow, Real.sq_sqrt (by norm_num)]; linarith)
    unfold en; nlinarith
  obtain ⟨c, i, j⟩ := q
  have t0 : th 0 0 = 0 ∧ th 0 1 = 1 / 2 := by simp [th]
  have t1 : th 1 0 = 1 / 2 ∧ th 1 1 = 0 := by simp [th]
  have t2 : th 2 0 = 1 / 2 ∧ th 2 1 = 1 / 2 := by simp [th]
  rcases (by decide : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2) c with rfl | rfl | rfl
  · have e : qs (0, i, j) = (i : ℝ) ^ 2 + ((j : ℝ) + 1 / 2) ^ 2 := by unfold qs; dsimp only; rw [t0.1, t0.2, add_zero]
    by_cases hi : i = 0
    · subst hi
      by_cases h0 : j = 0
      · subst h0; exact Or.inl ⟨by decide, A _ (by rw [e]; norm_num)⟩
      by_cases h1 : j = -1
      · subst h1; exact Or.inl ⟨by decide, A _ (by rw [e]; norm_num)⟩
      · refine Or.inr (B _ ?_); rw [e]; have := half_big h0 h1; push_cast; linarith
    · refine Or.inr (B _ ?_); rw [e]; linarith [int_sq_ge hi, sq_nonneg ((j : ℝ) + 1 / 2)]
  · have e : qs (1, i, j) = ((i : ℝ) + 1 / 2) ^ 2 + (j : ℝ) ^ 2 := by unfold qs; dsimp only; rw [t1.1, t1.2, add_zero]
    by_cases hj : j = 0
    · subst hj
      by_cases h0 : i = 0
      · subst h0; exact Or.inl ⟨by decide, A _ (by rw [e]; norm_num)⟩
      by_cases h1 : i = -1
      · subst h1; exact Or.inl ⟨by decide, A _ (by rw [e]; norm_num)⟩
      · refine Or.inr (B _ ?_); rw [e]; have := half_big h0 h1; push_cast; linarith
    · refine Or.inr (B _ ?_); rw [e]; linarith [int_sq_ge hj, sq_nonneg ((i : ℝ) + 1 / 2)]
  · have e : qs (2, i, j) = ((i : ℝ) + 1 / 2) ^ 2 + ((j : ℝ) + 1 / 2) ^ 2 := by unfold qs; dsimp only; rw [t2.1, t2.2]
    refine Or.inr (B _ ?_); rw [e]; linarith [half_sq i, half_sq j]

theorem en_Q4 {q : QQm} (h : q ∈ Q4) : en q = Real.pi := by
  have p := Real.pi_pos
  have A : qs q = 1 / 4 → en q = Real.pi := fun h => by
    unfold en; rw [h, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring
  simp only [Q4, mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl <;> exact A (by unfold qs; simp [th]; try norm_num)

theorem Ea_single (q : QQm) : Ea (Finsupp.single q 1) = en q := by
  unfold Ea; rw [Finsupp.sum_single_index (by simp)]; simp

theorem sqrt2_lt : √2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
theorem sqrt2_gt : 1.41 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)

/-- The occupation numbers of energy below `√2 π`. -/
theorem low_occ {a : QQm →₀ ℕ} (h : Ea a < √2 * Real.pi) : a = 0 ∨ ∃ q ∈ Q4, a = Finsupp.single q 1 := by
  have p := Real.pi_pos
  by_cases h0 : a = 0
  · exact Or.inl h0
  right
  obtain ⟨q, hq⟩ := Finsupp.support_nonempty_iff.2 h0
  have nn : ∀ q ∈ a.support, 0 ≤ (a q : ℝ) * en q := fun q _ => mul_nonneg (Nat.cast_nonneg _) (p.le.trans (en_ge q))
  have m1 : ∀ q ∈ a.support, (1 : ℝ) ≤ a q := fun q hq => by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hq)
  have s1 : (a q : ℝ) * en q ≤ Ea a := single_le_sum (f := fun q => (a q : ℝ) * en q) nn hq
  have s2 := sqrt2_lt
  have aq : a q = 1 := by
    by_contra r
    have : (2 : ℝ) ≤ a q := by exact_mod_cast (by have := Finsupp.mem_support_iff.1 hq; omega : 2 ≤ a q)
    nlinarith [en_ge q]
  have q4 : q ∈ Q4 := by
    rcases en_cases q with r | r
    · exact r.1
    · rw [aq, Nat.cast_one, one_mul] at s1; linarith
  refine ⟨q, q4, ?_⟩
  ext q'
  by_cases e : q = q'
  · subst e; rw [aq, Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne (Ne.symm e)]
    by_contra r
    have hq' : q' ∈ a.support := Finsupp.mem_support_iff.2 r
    have : (a q : ℝ) * en q + (a q' : ℝ) * en q' ≤ Ea a := by
      have := sum_le_sum_of_subset_of_nonneg (f := fun q => (a q : ℝ) * en q) (s := {q, q'}) (t := a.support) (by
        intro z hz; rcases mem_insert.1 hz with rfl | hz
        · exact hq
        · rw [mem_singleton.1 hz]; exact hq') fun i hi _ => nn i hi
      rwa [sum_pair e] at this
    nlinarith [en_ge q, en_ge q', m1 q hq, m1 q' hq']

/-- The number of free levels up to `x`, for `π ≤ x < √2 π`: the vacuum and four states of energy `π`. -/
theorem five_levels {x : ℝ} (h1 : Real.pi ≤ x) (h2 : x < √2 * Real.pi) : {a | Ea a ≤ x}.ncard = 5 := by
  classical
  have p := Real.pi_pos
  have e : {a | Ea a ≤ x} = ↑(insert 0 (Q4.image fun q => (Finsupp.single q 1 : QQm →₀ ℕ))) := by
    ext a
    simp only [Set.mem_setOf_eq, coe_insert, coe_image, Set.mem_insert_iff, Set.mem_image, mem_coe]
    constructor
    · intro h
      rcases low_occ (h.trans_lt h2) with r | ⟨q, hq, r⟩
      · exact Or.inl r
      · exact Or.inr ⟨q, hq, r.symm⟩
    · rintro (rfl | ⟨q, hq, rfl⟩)
      · rw [Ea_zero]; linarith
      · rw [Ea_single, en_Q4 hq]; exact h1
  rw [e, Set.ncard_coe_finset, card_insert_of_notMem, card_image_of_injective _ (Finsupp.single_left_injective one_ne_zero), Q4_card]
  intro h
  obtain ⟨q, -, hq⟩ := mem_image.1 h
  exact one_ne_zero (Finsupp.single_eq_zero.1 hq)

theorem no_level {x : ℝ} (h0 : 0 < x) (h1 : x ≠ Real.pi) (h2 : x < √2 * Real.pi) : ∀ a, Ea a ≠ x := fun a h => by
  rcases low_occ (h.trans_lt h2) with r | ⟨q, hq, r⟩
  · rw [r, Ea_zero] at h; linarith
  · rw [r, Ea_single, en_Q4 hq] at h; exact h1 h.symm

/-- **The mass gap at finite volume**: `n log (λ₀/λ)` is within `δ` of `π` for exactly four eigenvalues, and all the other ones are
above `√2 π - δ`. -/
theorem gap (ν : Measure SU2) [ν.IsHaarMeasure] [IsProbabilityMeasure ν] {δ : ℝ} (d0 : 0 < δ) (d1 : δ < 1 / 2) :
    ∃ (C : ℝ) (N : ℕ), 1 ≤ C ∧ ∀ (n : ℕ) [NeZero n], N ≤ n → ∀ β : ℝ, C * (n : ℝ) ^ 5 ≤ β →
    ∀ T : HS ν n →L[ℝ] HS ν n, IsTr ν n β T → ∀ (ι : Type) (b : HilbertBasis ι ℝ (HS ν n)) (l : ι → ℝ), (∀ i, T (b i) = l i • b i) →
      ∃ i0, 0 < l i0 ∧ ∃ s : Finset ι, s.card = 4 ∧ i0 ∉ s ∧
        (∀ i ∈ s, l i0 * Real.exp (-((Real.pi + δ) / n)) ≤ l i ∧ l i < l i0 * Real.exp (-((Real.pi - δ) / n))) ∧
        ∀ i, i ≠ i0 → i ∉ s → |l i| < l i0 * Real.exp (-((√2 * Real.pi - δ) / n)) := by
  have p := Real.pi_gt_three
  have r2 := sqrt2_gt
  have w : Real.pi + δ < √2 * Real.pi - δ := by nlinarith
  obtain ⟨C1, N1, k1, H1⟩ := spectrum ν (x := Real.pi - δ) (by linarith) (no_level (by linarith) (by linarith) (by linarith))
  obtain ⟨C2, N2, k2, H2⟩ := spectrum ν (x := Real.pi + δ) (by linarith) (no_level (by linarith) (by linarith) (by linarith))
  obtain ⟨C3, N3, k3, H3⟩ := spectrum ν (x := √2 * Real.pi - δ) (by linarith) (no_level (by linarith) (by linarith) (by linarith))
  refine ⟨C1 + C2 + C3, N1 + N2 + N3 + 1, by linarith, fun n _ hn β hβ T hT ι b l hb => ?_⟩
  classical
  have n5 : (0 : ℝ) ≤ (n : ℝ) ^ 5 := by positivity
  have cc : ∀ C, C ≤ C1 + C2 + C3 → C * (n : ℝ) ^ 5 ≤ β := fun C h => (mul_le_mul_of_nonneg_right h n5).trans hβ
  obtain ⟨i1, a1, u1, f1, g1, p1⟩ := H1 n (by omega) β (cc _ (by linarith)) T hT ι b l hb
  obtain ⟨i2, a2, u2, f2, g2, p2⟩ := H2 n (by omega) β (cc _ (by linarith)) T hT ι b l hb
  obtain ⟨i3, a3, u3, f3, g3, p3⟩ := H3 n (by omega) β (cc _ (by linarith)) T hT ι b l hb
  have e2 : i2 = i1 := by
    by_contra h
    have := u1 i2 h; have := u2 i1 (Ne.symm h); have := le_abs_self (l i1); have := le_abs_self (l i2); linarith
  have e3 : i3 = i1 := by
    by_contra h
    have := u1 i3 h; have := u3 i1 (Ne.symm h); have := le_abs_self (l i1); have := le_abs_self (l i3); linarith
  subst e2; subst e3
  rw [lev_one (by linarith) (by linarith)] at g1
  rw [five_levels (by linarith) (by linarith)] at g2 g3
  have nr : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have mem : ∀ y : ℝ, 0 ≤ y → l i3 * Real.exp (-(y / n)) ≤ |l i3| := fun y hy => by
    rw [abs_of_pos a3]; exact mul_le_of_le_one_right a3.le (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
  have sub : {i | l i3 * Real.exp (-((Real.pi + δ) / n)) ≤ |l i|} ⊆ {i | l i3 * Real.exp (-((√2 * Real.pi - δ) / n)) ≤ |l i|} := fun i hi =>
    le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (by gcongr))) a3.le) hi
  have eq := Set.eq_of_subset_of_ncard_le sub (by rw [g2, g3]) f3
  obtain ⟨j, hj⟩ := Set.ncard_eq_one.1 g1
  have hj3 : i3 = j := by have : i3 ∈ {i | l i3 * Real.exp (-((Real.pi - δ) / n)) ≤ |l i|} := mem _ (by linarith)
                          rw [hj] at this; exact this
  refine ⟨i3, a3, f3.toFinset.erase i3, ?_, notMem_erase _ _, fun i hi => ?_, fun i h1 h2 => ?_⟩
  · rw [card_erase_of_mem (f3.mem_toFinset.2 (mem _ (by linarith))), ← Set.ncard_eq_toFinset_card _ f3, g3]
  · obtain ⟨ne, hi⟩ := mem_erase.1 hi
    have m3 := f3.mem_toFinset.1 hi
    have m2 := m3
    rw [← eq] at m2
    have ps := p3 i m3
    have : ¬ l i3 * Real.exp (-((Real.pi - δ) / n)) ≤ |l i| := fun q => by
      have : i ∈ {i | l i3 * Real.exp (-((Real.pi - δ) / n)) ≤ |l i|} := q
      rw [hj, ← hj3] at this; exact ne this
    have m2' : l i3 * Real.exp (-((Real.pi + δ) / n)) ≤ |l i| := m2
    rw [abs_of_pos ps] at this m2'
    exact ⟨m2', not_le.1 this⟩
  · by_contra q
    exact h2 (mem_erase.2 ⟨h1, f3.mem_toFinset.2 (not_lt.1 q)⟩)

end P4.Tor
