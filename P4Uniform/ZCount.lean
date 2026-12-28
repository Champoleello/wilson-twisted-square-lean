import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Counting from finitely many moments
-/

open Finset

namespace P4.Tor
universe u v
variable {A : Type v}

theorem pow_summable {ι : Type*} {w : ι → ℝ} (w0 : ∀ i, 0 ≤ w i) (h : Summable w) (k : ℕ) : Summable fun i => w i ^ (k + 1) := by
  refine Summable.of_nonneg_of_le (fun i => pow_nonneg (w0 i) _) (fun i => ?_) (h.mul_left ((∑' i, w i) ^ k))
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (w0 i) (h.le_tsum i fun j _ => w0 j) k) (w0 i)

theorem fun_summable {ι : Type*} {w : ι → ℝ} (w0 : ∀ i, 0 ≤ w i) (h : Summable w) {f : ℝ → ℝ} (cf : Continuous f) : Summable fun i => w i * f (w i) := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := ∑' i, w i)).exists_bound_of_continuousOn cf.continuousOn
  refine Summable.of_norm_bounded (h.mul_right B) fun i => ?_
  rw [norm_mul, Real.norm_of_nonneg (w0 i)]
  exact mul_le_mul_of_nonneg_left (hB _ ⟨w0 i, h.le_tsum i fun j _ => w0 j⟩) (w0 i)

theorem poly_sum {ι : Type*} {w : ι → ℝ} (w0 : ∀ i, 0 ≤ w i) (h : Summable w) (p : Polynomial ℝ) :
    ∑' i, w i * p.eval (w i) = ∑ k ∈ range (p.natDegree + 1), p.coeff k * ∑' i, w i ^ (k + 1) := by
  have e : ∀ i, w i * p.eval (w i) = ∑ k ∈ range (p.natDegree + 1), p.coeff k * w i ^ (k + 1) := fun i => by
    rw [Polynomial.eval_eq_sum_range, mul_sum]; exact sum_congr rfl fun k _ => by ring
  simp only [e]
  rw [Summable.tsum_finsetSum fun k _ => (pow_summable w0 h k).mul_left _]
  exact sum_congr rfl fun k _ => tsum_mul_left

theorem keyA {S ε : ℝ} (S0 : 0 ≤ S) (e0 : 0 < ε) {f : ℝ → ℝ} (cf : Continuous f) {p : Polynomial ℝ} (hp : ∀ x ∈ Set.Icc 0 (S + 1), |p.eval x - f x| < ε / (4 * (S + 1)))
    {κ : Type*} {z : κ → ℝ} (z0 : ∀ i, 0 ≤ z i) (hz : Summable z) (hZ : ∑' i, z i ≤ S + 1) : |∑' i, z i * f (z i) - ∑' i, z i * p.eval (z i)| ≤ ε / 4 := by
  have a1 := fun_summable z0 hz cf
  have a2 := fun_summable z0 hz p.continuous
  rw [← a1.tsum_sub a2]
  have b : ∀ i, |z i * f (z i) - z i * p.eval (z i)| ≤ ε / (4 * (S + 1)) * z i := fun i => by
    rw [← mul_sub, abs_mul, abs_of_nonneg (z0 i), mul_comm, abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (hp _ ⟨z0 i, (hz.le_tsum i fun j _ => z0 j).trans hZ⟩).le (z0 i)
  have := tsum_of_norm_bounded (hz.hasSum.mul_left (ε / (4 * (S + 1)))) (f := fun i => z i * f (z i) - z i * p.eval (z i)) b
  rw [Real.norm_eq_abs] at this
  refine this.trans ((mul_le_mul_of_nonneg_left hZ (by positivity)).trans (le_of_eq ?_))
  field_simp

/-- Convergence of finitely many moments controls a continuous test function. -/
theorem approx {s : A → ℝ} (s0 : ∀ a, 0 ≤ s a) (hs : Summable s) {f : ℝ → ℝ} (cf : Continuous f) {ε : ℝ} (e0 : 0 < ε) :
    ∃ N : ℕ, ∃ η : ℝ, 0 < η ∧ ∀ (ι : Type u) (w : ι → ℝ), (∀ i, 0 ≤ w i) → (∀ k, 1 ≤ k → k ≤ N → Summable (fun i => w i ^ k) ∧ |∑' i, w i ^ k - ∑' a, s a ^ k| ≤ η) →
      Summable w ∧ |∑' i, w i * f (w i) - ∑' a, s a * f (s a)| < ε := by
  obtain ⟨S, hS⟩ : ∃ S, S = ∑' a, s a := ⟨_, rfl⟩
  have S0 : 0 ≤ S := hS ▸ tsum_nonneg s0
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 (S + 1) f cf.continuousOn (ε / (4 * (S + 1))) (by positivity)
  obtain ⟨P, hP⟩ : ∃ P, P = ∑ k ∈ range (p.natDegree + 1), |p.coeff k| := ⟨_, rfl⟩
  have P0 : 0 ≤ P := hP ▸ sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨p.natDegree + 1, min 1 (ε / (4 * (P + 1))), lt_min one_pos (by positivity), fun ι w w0 h => ?_⟩
  have h1 := h 1 le_rfl (by omega)
  simp only [pow_one] at h1
  obtain ⟨sw, b1⟩ := h1
  rw [← hS] at b1
  have W : ∑' i, w i ≤ S + 1 := by have := (abs_le.1 (b1.trans (min_le_left _ _))).2; linarith
  refine ⟨sw, ?_⟩
  have k1 := keyA S0 e0 cf hp w0 sw W
  have k2 := keyA S0 e0 cf hp s0 hs (by linarith)
  have k3 : |∑' i, w i * p.eval (w i) - ∑' a, s a * p.eval (s a)| ≤ ε / 4 := by
    rw [poly_sum w0 sw, poly_sum s0 hs, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ k ∈ range (p.natDegree + 1), |p.coeff k| * (ε / (4 * (P + 1))) := by
          refine sum_le_sum fun k hk => ?_
          rw [← mul_sub, abs_mul]
          exact mul_le_mul_of_nonneg_left (((h (k + 1) (by omega) (by have := mem_range.1 hk; omega)).2).trans (min_le_right _ _)) (abs_nonneg _)
      _ = P / (P + 1) * (ε / 4) := by rw [← sum_mul, ← hP]; field_simp
      _ ≤ 1 * (ε / 4) := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).2 (by linarith)) (by positivity)
      _ = _ := one_mul _
  rw [abs_le] at k1 k2 k3
  rw [abs_lt]; constructor <;> linarith

/-- Ramp function: zero up to `a`, one from `b` on, divided by the variable. -/
noncomputable def rmp (a b x : ℝ) : ℝ := max 0 (min 1 ((x - a) / (b - a))) / max x a

theorem rmp_cont {a b : ℝ} (a0 : 0 < a) : Continuous (rmp a b) := by
  unfold rmp
  exact (continuous_const.max (continuous_const.min ((continuous_id.sub continuous_const).div_const _))).div (continuous_id.max continuous_const) fun x => (lt_max_of_lt_right a0).ne'

theorem rmp_lo {a b x : ℝ} (ab : a < b) (h : x ≤ a) : x * rmp a b x = 0 := by
  have : (x - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  unfold rmp; rw [max_eq_left ((min_le_right _ _).trans this)]; simp

theorem rmp_hi {a b x : ℝ} (a0 : 0 < a) (ab : a < b) (h : b ≤ x) : x * rmp a b x = 1 := by
  have : 1 ≤ (x - a) / (b - a) := (one_le_div (by linarith)).2 (by linarith)
  have x0 : 0 < x := by linarith
  unfold rmp; rw [min_eq_left this, max_eq_right zero_le_one, max_eq_left (by linarith)]; field_simp

theorem rmp_mem {a b x : ℝ} (a0 : 0 < a) (ab : a < b) (x0 : 0 ≤ x) : 0 ≤ x * rmp a b x ∧ x * rmp a b x ≤ 1 := by
  rcases le_total x a with h | h
  · rw [rmp_lo ab h]; norm_num
  · have x1 : 0 < x := by linarith
    have : x * rmp a b x = max 0 (min 1 ((x - a) / (b - a))) := by unfold rmp; rw [max_eq_left h]; field_simp
    rw [this]; exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem fin_ge {ι : Type*} {w : ι → ℝ} (h : Summable w) {y : ℝ} (y0 : 0 < y) : {i | y ≤ w i}.Finite := by
  have := h.tendsto_cofinite_zero.eventually (gt_mem_nhds y0)
  rw [Filter.eventually_cofinite] at this
  exact this.subset fun i hi => not_lt.2 hi

theorem ind_sum {ι : Type*} {p : ι → Prop} (h : {i | p i}.Finite) {g : ι → ℝ} (h1 : ∀ i, p i → g i = 1) (h0 : ∀ i, ¬p i → g i = 0) : ∑' i, g i = ({i | p i}.ncard : ℝ) := by
  classical
  rw [tsum_eq_sum (s := h.toFinset) fun i hi => h0 i fun q => hi (h.mem_toFinset.2 q), sum_congr rfl fun i hi => h1 i (h.mem_toFinset.1 hi), sum_const, nsmul_eq_mul, mul_one,
    Set.ncard_eq_toFinset_card _ h]

/-- **Counting lemma.** Finitely many moments determine the number of points above a level that is not a limit point. -/
theorem count {s : A → ℝ} (s0 : ∀ a, 0 ≤ s a) (hs : Summable s) {y : ℝ} (y0 : 0 < y) (hy : ∀ a, s a ≠ y) :
    ∃ N : ℕ, ∃ η : ℝ, 0 < η ∧ ∀ (ι : Type u) (w : ι → ℝ), (∀ i, 0 ≤ w i) → (∀ k, 1 ≤ k → k ≤ N → Summable (fun i => w i ^ k) ∧ |∑' i, w i ^ k - ∑' a, s a ^ k| ≤ η) →
      {i | y ≤ w i}.Finite ∧ {i | y ≤ w i}.ncard = {a | y ≤ s a}.ncard := by
  obtain ⟨δ, d0, dy, hδ⟩ : ∃ δ, 0 < δ ∧ δ < y ∧ ∀ a, s a ≤ y - δ ∨ y + δ ≤ s a := by
    have F := fin_ge hs (half_pos y0)
    obtain ⟨d, hd, H⟩ : ∃ d, 0 < d ∧ ∀ a ∈ F.toFinset, d ≤ |s a - y| := by
      rcases F.toFinset.eq_empty_or_nonempty with q | q
      · exact ⟨1, one_pos, fun a ha => by rw [q] at ha; simp at ha⟩
      · obtain ⟨a, -, ha⟩ := F.toFinset.exists_min_image (fun a => |s a - y|) q
        exact ⟨|s a - y|, abs_pos.2 (sub_ne_zero.2 (hy a)), ha⟩
    refine ⟨min d (y / 2), lt_min hd (half_pos y0), (min_le_right _ _).trans_lt (half_lt_self y0), fun a => ?_⟩
    have m1 := min_le_left d (y / 2)
    have m2 := min_le_right d (y / 2)
    by_cases q : y / 2 ≤ s a
    · have := H a (F.mem_toFinset.2 q)
      rcases le_abs.1 this with r | r
      · right; linarith
      · left; linarith
    · left; linarith [not_le.1 q]
  have Fs := fin_ge hs y0
  have a0 : 0 < y - δ := by linarith
  obtain ⟨N1, η1, e1, H1⟩ := approx.{u} s0 hs (rmp_cont (b := y) a0) one_pos
  obtain ⟨N2, η2, e2, H2⟩ := approx.{u} s0 hs (rmp_cont (b := y + δ) y0) one_pos
  refine ⟨max N1 N2, min η1 η2, lt_min e1 e2, fun ι w w0 h => ?_⟩
  obtain ⟨sw, b1⟩ := H1 ι w w0 fun k k1 k2 => ⟨(h k k1 (k2.trans (le_max_left _ _))).1, (h k k1 (k2.trans (le_max_left _ _))).2.trans (min_le_left _ _)⟩
  obtain ⟨-, b2⟩ := H2 ι w w0 fun k k1 k2 => ⟨(h k k1 (k2.trans (le_max_right _ _))).1, (h k k1 (k2.trans (le_max_right _ _))).2.trans (min_le_right _ _)⟩
  have Fw := fin_ge sw y0
  refine ⟨Fw, ?_⟩
  have c1 : ∑' a, s a * rmp (y - δ) y (s a) = ({a | y ≤ s a}.ncard : ℝ) := ind_sum Fs (fun a q => rmp_hi a0 (by linarith) q) fun a q => rmp_lo (by linarith) ((hδ a).resolve_right fun r => q (by linarith))
  have c2 : ∑' a, s a * rmp y (y + δ) (s a) = ({a | y ≤ s a}.ncard : ℝ) := ind_sum Fs (fun a q => rmp_hi y0 (by linarith) ((hδ a).resolve_left fun r => by linarith)) fun a q => rmp_lo (by linarith) (not_le.1 q).le
  classical
  have c0 : ∑' i, (if y ≤ w i then (1 : ℝ) else 0) = ({i | y ≤ w i}.ncard : ℝ) := ind_sum Fw (fun i q => if_pos q) fun i q => if_neg q
  have sc : Summable fun i => if y ≤ w i then (1 : ℝ) else 0 := summable_of_ne_finset_zero (s := Fw.toFinset) fun i hi => if_neg fun q => hi (Fw.mem_toFinset.2 q)
  have d1 : ({i | y ≤ w i}.ncard : ℝ) ≤ ∑' i, w i * rmp (y - δ) y (w i) := by
    rw [← c0]
    refine sc.tsum_le_tsum (fun i => ?_) (fun_summable w0 sw (rmp_cont a0))
    split_ifs with q
    · exact (rmp_hi a0 (by linarith) q).ge
    · exact (rmp_mem a0 (by linarith) (w0 i)).1
  have d2 : ∑' i, w i * rmp y (y + δ) (w i) ≤ ({i | y ≤ w i}.ncard : ℝ) := by
    rw [← c0]
    refine (fun_summable w0 sw (rmp_cont y0)).tsum_le_tsum (fun i => ?_) sc
    split_ifs with q
    · exact (rmp_mem y0 (by linarith) (w0 i)).2
    · exact (rmp_lo (by linarith) (not_le.1 q).le).le
  rw [c1, abs_lt] at b1
  rw [c2, abs_lt] at b2
  have r1 : ({i | y ≤ w i}.ncard : ℝ) < {a | y ≤ s a}.ncard + 1 := by linarith
  have r2 : ({a | y ≤ s a}.ncard : ℝ) < {i | y ≤ w i}.ncard + 1 := by linarith
  have r1' : {i | y ≤ w i}.ncard < {a | y ≤ s a}.ncard + 1 := by exact_mod_cast r1
  have r2' : {a | y ≤ s a}.ncard < {i | y ≤ w i}.ncard + 1 := by exact_mod_cast r2
  omega

end P4.Tor
