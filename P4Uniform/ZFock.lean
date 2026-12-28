import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Sums over occupation numbers
-/

open Finset ENNReal
set_option linter.unusedSectionVars false

namespace P4.Tor
variable {Q : Type*} [DecidableEq Q]

/-- Weight of an occupation number. -/
noncomputable def fw (X : Q → ℝ) (a : Q →₀ ℕ) : ℝ := a.prod fun q m => X q ^ m

theorem fw_nonneg {X : Q → ℝ} (h : ∀ q, 0 ≤ X q) (a : Q →₀ ℕ) : 0 ≤ fw X a := prod_nonneg fun q _ => pow_nonneg (h q) _

/-- Sum over occupation numbers supported in a finite set. -/
theorem fock_fin (s : Finset Q) (X : Q → ℝ≥0∞) :
    ∑' a : Q →₀ ℕ, (if a.support ⊆ s then a.prod fun q m => X q ^ m else 0) = ∏ q ∈ s, (1 - X q)⁻¹ := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty, tsum_eq_single 0 fun a ha => if_neg fun q => ha (Finsupp.support_eq_empty.1 (Finset.subset_empty.1 q))]
    simp
  | insert q s hq ih =>
    rw [prod_insert hq, ← ENNReal.tsum_geometric, ← ih, ← ENNReal.tsum_mul_right]
    simp only [← ENNReal.tsum_mul_left]
    rw [← ENNReal.tsum_prod (f := fun k (a : Q →₀ ℕ) => X q ^ k * if a.support ⊆ s then a.prod fun q m => X q ^ m else 0)]
    have z : ∀ p : ℕ × (Q →₀ ℕ), ¬ p.2.support ⊆ s → (X q ^ p.1 * if p.2.support ⊆ s then p.2.prod fun q m => X q ^ m else 0) = 0 := fun p h => by rw [if_neg h, mul_zero]
    refine tsum_eq_tsum_of_ne_zero_bij (fun p : ↥(Function.support fun p : ℕ × (Q →₀ ℕ) => X q ^ p.1 * if p.2.support ⊆ s then p.2.prod fun q m => X q ^ m else 0) => p.1.2 + Finsupp.single q p.1.1) ?_ ?_ ?_
    · rintro ⟨⟨k, a⟩, h1⟩ ⟨⟨k', a'⟩, h2⟩ e
      have s1 : a.support ⊆ s := by by_contra h; exact h1 (z _ h)
      have s2 : a'.support ⊆ s := by by_contra h; exact h2 (z _ h)
      have n1 : a q = 0 := Finsupp.notMem_support_iff.1 fun h => hq (s1 h)
      have n2 : a' q = 0 := Finsupp.notMem_support_iff.1 fun h => hq (s2 h)
      have e' : a + Finsupp.single q k = a' + Finsupp.single q k' := e
      have k1 := DFunLike.congr_fun e' q
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, n1, n2, zero_add] at k1
      subst k1
      have := add_right_cancel e'
      subst this; rfl
    · intro a ha
      have sa : a.support ⊆ insert q s := by by_contra h; exact ha (if_neg h)
      have sb : (a.erase q).support ⊆ s := by
        rw [Finsupp.support_erase]; intro x hx
        exact (mem_insert.1 (sa (mem_of_mem_erase hx))).resolve_left (ne_of_mem_erase hx)
      refine ⟨⟨(a q, a.erase q), ?_⟩, Finsupp.erase_add_single q a⟩
      have : (if a.support ⊆ insert q s then a.prod fun q m => X q ^ m else 0) ≠ 0 := ha
      rw [if_pos sa, ← Finsupp.mul_prod_erase' a q _ fun _ => pow_zero _] at this
      change X q ^ a q * (if (a.erase q).support ⊆ s then _ else 0) ≠ 0
      rw [if_pos sb]; exact this
    · rintro ⟨⟨k, a⟩, h1⟩
      have s1 : a.support ⊆ s := by by_contra h; exact h1 (z _ h)
      have n1 : a q = 0 := Finsupp.notMem_support_iff.1 fun h => hq (s1 h)
      have sa : (a + Finsupp.single q k).support ⊆ insert q s := by
        refine Finsupp.support_add.trans (union_subset (s1.trans (subset_insert _ _)) ?_)
        exact Finsupp.support_single_subset.trans (singleton_subset_iff.2 (mem_insert_self _ _))
      change (if (a + Finsupp.single q k).support ⊆ insert q s then _ else 0) = X q ^ k * (if a.support ⊆ s then _ else 0)
      rw [if_pos sa, if_pos s1, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _), mul_comm]
      congr 1
      exact Finsupp.prod_single_index (pow_zero _)

theorem fw_ofReal {X : Q → ℝ} (h : ∀ q, 0 ≤ X q) (a : Q →₀ ℕ) : ENNReal.ofReal (fw X a) = a.prod fun q m => ENNReal.ofReal (X q) ^ m := by
  unfold fw Finsupp.prod
  rw [ENNReal.ofReal_prod_of_nonneg fun q _ => pow_nonneg (h q) _]
  exact prod_congr rfl fun q _ => ENNReal.ofReal_pow (h q) _

theorem inv_ofReal {x : ℝ} (h0 : 0 ≤ x) (h : x < 1) : (1 - ENNReal.ofReal x)⁻¹ = ENNReal.ofReal (1 - x)⁻¹ := by
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ h0, ENNReal.ofReal_inv_of_pos (by linarith)]

/-- Finitely many modes. -/
theorem fock_hasSum {X : Q → ℝ} (h0 : ∀ q, 0 ≤ X q) (h1 : ∀ q, X q < 1) {s : Finset Q} (hs : ∀ q, q ∉ s → X q = 0) :
    HasSum (fw X) (∏ q ∈ s, (1 - X q)⁻¹) := by
  have p0 : 0 ≤ ∏ q ∈ s, (1 - X q)⁻¹ := prod_nonneg fun q _ => inv_nonneg.2 (by linarith [h1 q])
  have e : ∑' a, ENNReal.ofReal (fw X a) = ENNReal.ofReal (∏ q ∈ s, (1 - X q)⁻¹) := by
    rw [ENNReal.ofReal_prod_of_nonneg fun q _ => inv_nonneg.2 (by linarith [h1 q]), ← prod_congr rfl fun q _ => inv_ofReal (h0 q) (h1 q), ← fock_fin]
    refine tsum_congr fun a => ?_
    split_ifs with q
    · exact fw_ofReal h0 a
    · obtain ⟨x, hx, hx'⟩ := not_subset.1 q
      have : fw X a = 0 := prod_eq_zero hx (by dsimp only; rw [hs x hx']; exact zero_pow (Finsupp.mem_support_iff.1 hx))
      rw [this, ENNReal.ofReal_zero]
  have S : Summable (fw X) := by
    have := ENNReal.summable_toReal (f := fun a => ENNReal.ofReal (fw X a)) (by rw [e]; exact ENNReal.ofReal_ne_top)
    exact this.congr fun a => ENNReal.toReal_ofReal (fw_nonneg h0 a)
  have := S.hasSum
  rwa [← (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg (fw_nonneg h0)) p0).1 (by rw [ENNReal.ofReal_tsum_of_nonneg (fw_nonneg h0) S, e])]

/-- Summability over all occupation numbers. -/
theorem fock_summable {Y : Q → ℝ} (h0 : ∀ q, 0 ≤ Y q) {r : ℝ} (r1 : r < 1) (h1 : ∀ q, Y q ≤ r) (hY : Summable Y) : Summable (fw Y) := by
  refine summable_of_sum_le (fw_nonneg h0) (c := Real.exp ((1 - r)⁻¹ * ∑' q, Y q)) fun u => ?_
  obtain ⟨s, hs⟩ : ∃ s : Finset Q, s = u.biUnion Finsupp.support := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : Q → ℝ, X = fun q => if q ∈ s then Y q else 0 := ⟨_, rfl⟩
  have X0 : ∀ q, 0 ≤ X q := fun q => by rw [hX]; dsimp only; split_ifs; exacts [h0 q, le_rfl]
  have X1 : ∀ q, X q < 1 := fun q => by rw [hX]; dsimp only; split_ifs; exacts [(h1 q).trans_lt r1, one_pos]
  have H := fock_hasSum X0 X1 (s := s) fun q hq => by rw [hX]; exact if_neg hq
  have e : ∀ a ∈ u, fw Y a = fw X a := fun a ha => prod_congr rfl fun q hq => by
    have : q ∈ s := by rw [hs]; exact mem_biUnion.2 ⟨a, ha, hq⟩
    rw [hX]; dsimp only; rw [if_pos this]
  rw [sum_congr rfl e]
  refine (H.summable.sum_le_tsum u fun a _ => fw_nonneg X0 a).trans ?_
  rw [H.tsum_eq]
  have b : ∀ q ∈ s, (1 - X q)⁻¹ ≤ Real.exp ((1 - r)⁻¹ * Y q) := fun q hq => by
    have eq : X q = Y q := by rw [hX]; exact if_pos hq
    have y0 := h0 q
    have y1 := h1 q
    rw [eq]
    have d : 0 < 1 - Y q := by linarith
    have : (1 - Y q)⁻¹ ≤ 1 + (1 - r)⁻¹ * Y q := by
      have i : (1 - Y q)⁻¹ = 1 + (1 - Y q)⁻¹ * Y q := by field_simp; ring
      rw [i]
      have := mul_le_mul_of_nonneg_right (inv_anti₀ (by linarith) (by linarith : 1 - r ≤ 1 - Y q)) y0
      linarith
    exact this.trans (by linarith [Real.add_one_le_exp ((1 - r)⁻¹ * Y q)])
  refine (prod_le_prod (fun q _ => inv_nonneg.2 (by linarith [X1 q])) b).trans ?_
  rw [← Real.exp_sum, ← mul_sum]
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hY.sum_le_tsum s fun q _ => h0 q) (inv_nonneg.2 (by linarith)))

/-- **Dominated convergence for occupation number sums.** -/
theorem fock_tendsto {α : Type*} {F : Filter α} {X : α → Q → ℝ} {Z Y : Q → ℝ} (h0 : ∀ᶠ n in F, ∀ q, 0 ≤ X n q ∧ X n q ≤ Y q) {r : ℝ} (r1 : r < 1) (Y0 : ∀ q, 0 ≤ Y q) (h1 : ∀ q, Y q ≤ r)
    (hY : Summable Y) (hZ : ∀ q, Filter.Tendsto (fun n => X n q) F (nhds (Z q))) : Filter.Tendsto (fun n => ∑' a, fw (X n) a) F (nhds (∑' a, fw Z a)) := by
  refine tendsto_tsum_of_dominated_convergence (fock_summable Y0 r1 h1 hY) (fun a => tendsto_finsetProd _ fun q _ => (hZ q).pow _) ?_
  filter_upwards [h0] with n hn a
  rw [Real.norm_of_nonneg (fw_nonneg (fun q => (hn q).1) a)]
  exact prod_le_prod (fun q _ => pow_nonneg (hn q).1 _) fun q _ => pow_le_pow_left₀ (hn q).1 (hn q).2 _

end P4.Tor
