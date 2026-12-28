import P4Uniform.ExNorm

/-!
# Exponential moment of the cubic form, with functionals that depend on the colour

As `ExCub` and `ExNorm`, for the twisted torus, where the signs at the wrap depend on the colour. For every order of the
three colours there is one structure `Cub`.
-/

open MeasureTheory ENNReal ProbabilityTheory Finset

namespace P4
set_option linter.unusedSectionVars false
variable {J T I I' : Type*} [Fintype J] [Fintype T] [Fintype I] [Fintype I']

section cubF
variable {μ : J → ℝ} {κ : T → ℝ} {K M : ℝ} (Q : Fin 3 → Bool → Cub μ κ I K M) (q : Fin 3 → Qua μ κ I' K M)

/-- The cubic form: a determinant in the three colours. -/
def PF (Q : Fin 3 → Bool → Cub μ κ I K M) (s : (J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)) → ℝ) : ℝ :=
  ∑ c : Fin 3, ((Q c true).t (cl3 c s) (cl3 (c + 1) s) (cl3 (c + 2) s) - (Q c false).t (cl3 c s) (cl3 (c + 2) s) (cl3 (c + 1) s))

theorem PF_neg (s) : PF Q (-s) = -PF Q s := by
  have h : ∀ c b x y v, (Q c b).t (-x) (-y) (-v) = -(Q c b).t x y v := fun c b x y v => by
    unfold Cub.t; simp only [map_neg, ← sum_neg_distrib]; exact sum_congr rfl fun i _ => by ring
  unfold PF
  simp only [cl_neg, h, ← sum_neg_distrib]
  exact sum_congr rfl fun c _ => by ring

/-- Sum of the random dual norms. -/
def GF (Q : Fin 3 → Bool → Cub μ κ I K M) (s : (J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)) → ℝ) : ℝ :=
  ∑ c : Fin 3, ((Q c true).G c (c + 1) (c + 2) s + (Q c false).G c (c + 2) (c + 1) s)

theorem GF_nonneg (s) : 0 ≤ GF Q s := sum_nonneg fun _ _ => add_nonneg (Cub.G_nonneg _ _ _ _ _) (Cub.G_nonneg _ _ _ _ _)

theorem mom_GF (hμ : ∀ j, 0 < μ j) (hκ : ∀ t, 0 < κ t) (hK : 0 ≤ K) :
    ∫⁻ s, ENNReal.ofReal (GF Q s) ∂nu3 μ κ ≤ ENNReal.ofReal (6 * (16 * K ^ 2 + 32 * K ^ 3) * Fintype.card I) := by
  obtain ⟨B, hB⟩ : ∃ B, B = (16 * K ^ 2 + 32 * K ^ 3) * Fintype.card I := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by rw [hB]; positivity
  have m := fun c b => (Q c b).measurable_G
  calc _ = ∑ c : Fin 3, ∫⁻ s, (ENNReal.ofReal ((Q c true).G c (c + 1) (c + 2) s) + ENNReal.ofReal ((Q c false).G c (c + 2) (c + 1) s)) ∂nu3 μ κ := by
        have mm : ∀ c : Fin 3, Measurable fun s => ENNReal.ofReal ((Q c true).G c (c + 1) (c + 2) s) + ENNReal.ofReal ((Q c false).G c (c + 2) (c + 1) s) := fun c =>
          (m _ _ _ _ _).ennreal_ofReal.add (m _ _ _ _ _).ennreal_ofReal
        rw [← lintegral_finsetSum _ fun c _ => mm c]
        refine lintegral_congr fun s => ?_
        unfold GF
        rw [ENNReal.ofReal_sum_of_nonneg fun c _ => add_nonneg (Cub.G_nonneg _ _ _ _ _) (Cub.G_nonneg _ _ _ _ _)]
        exact sum_congr rfl fun c _ => ENNReal.ofReal_add (Cub.G_nonneg _ _ _ _ _) (Cub.G_nonneg _ _ _ _ _)
    _ ≤ ∑ _c : Fin 3, (ENNReal.ofReal B + ENNReal.ofReal B) := sum_le_sum fun c _ => by
        rw [lintegral_add_left (m _ _ _ _ _).ennreal_ofReal, hB]
        have h : c ≠ c + 1 ∧ c ≠ c + 2 ∧ c + 1 ≠ c + 2 := by fin_cases c <;> decide
        exact add_le_add ((Q c true).mom_G hμ hκ hK h.1 h.2.1 h.2.2) ((Q c false).mom_G hμ hκ hK h.2.1 h.1 h.2.2.symm)
    _ = _ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_add B0 B0, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), hB]
        congr 1; push_cast; ring

/-- Increment of the cubic form. -/
theorem PF_incr (hμ : ∀ j, 0 ≤ μ j) (hκ : ∀ t, 0 ≤ κ t) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (Y d : (J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)) → ℝ) {n l : ℝ} (n0 : 0 ≤ n) (l0 : 0 ≤ l)
    (hn : Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) Y ≤ n ^ 2)
    (hl : Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) d ≤ l ^ 2) :
    |PF Q (Y + d) - PF Q Y| ≤ 6 * (√(3 * K * GF Q Y) * l + K * √M * (3 * n * l ^ 2 + l ^ 3)) := by
  obtain ⟨R, hR⟩ : ∃ R, R = √(3 * K * GF Q Y) * l + K * √M * (3 * n * l ^ 2 + l ^ 3) := ⟨_, rfl⟩
  have one : ∀ c : Fin 3, |(Q c true).t (cl3 c (Y + d)) (cl3 (c + 1) (Y + d)) (cl3 (c + 2) (Y + d)) - (Q c true).t (cl3 c Y) (cl3 (c + 1) Y) (cl3 (c + 2) Y)| ≤ R
      ∧ |(Q c false).t (cl3 c (Y + d)) (cl3 (c + 2) (Y + d)) (cl3 (c + 1) (Y + d)) - (Q c false).t (cl3 c Y) (cl3 (c + 2) Y) (cl3 (c + 1) Y)| ≤ R := fun c => by
    have s := single_le_sum (f := fun c : Fin 3 => (Q c true).G c (c + 1) (c + 2) Y + (Q c false).G c (c + 2) (c + 1) Y)
      (fun _ _ => add_nonneg (Cub.G_nonneg _ _ _ _ _) (Cub.G_nonneg _ _ _ _ _)) (mem_univ c)
    have g1 : (Q c true).G c (c + 1) (c + 2) Y ≤ GF Q Y := by unfold GF; linarith [(Q c false).G_nonneg c (c + 2) (c + 1) Y]
    have g2 : (Q c false).G c (c + 2) (c + 1) Y ≤ GF Q Y := by unfold GF; linarith [(Q c true).G_nonneg c (c + 1) (c + 2) Y]
    rw [hR]
    exact ⟨((Q c true).t_incr hμ hκ hK hM c (c + 1) (c + 2) Y d n0 l0 hn hl).trans (by gcongr),
      ((Q c false).t_incr hμ hκ hK hM c (c + 2) (c + 1) Y d n0 l0 hn hl).trans (by gcongr)⟩
  rw [← hR]
  have a := one 0; have b := one 1; have c := one 2
  unfold PF
  simp only [Fin.sum_univ_three, abs_le] at *
  constructor <;> linarith [a.1.1, a.1.2, a.2.1, a.2.2, b.1.1, b.1.2, b.2.1, b.2.2, c.1.1, c.1.2, c.2.1, c.2.2]

/-- Quartic plus quadratic form. -/
def UF (q : Fin 3 → Qua μ κ I' K M) (s : (J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)) → ℝ) : ℝ := ∑ c : Fin 3, ∑ i, ((q c).f i (cl3 c s) ^ 4 + (q c).f i (cl3 c s) ^ 2)

theorem UF_nonneg (s) : 0 ≤ UF q s := by unfold UF; positivity

theorem UF_le (hμ : ∀ j, 0 ≤ μ j) (hκ : ∀ t, 0 ≤ κ t) (hK : 0 ≤ K) (hM : 0 ≤ M) (s) {r : ℝ}
    (h : Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) s ≤ r) : UF q s ≤ K * M * r ^ 2 + K * M ^ 2 * r := by
  rw [Nsq_cl] at h
  have N0 := fun c => Nsq_nonneg hμ hκ (cl3 c s)
  have a : ∑ c : Fin 3, Nsq μ κ (cl3 c s) ^ 2 ≤ r ^ 2 := by
    refine (sum_sq_le_sq_sum_of_nonneg fun c _ => N0 c).trans ?_
    exact pow_le_pow_left₀ (sum_nonneg fun c _ => N0 c) h 2
  unfold UF
  calc _ ≤ ∑ c : Fin 3, (K * M * Nsq μ κ (cl3 c s) ^ 2 + K * M ^ 2 * Nsq μ κ (cl3 c s)) := sum_le_sum fun c _ => by
        rw [sum_add_distrib]; exact add_le_add ((q c).f4 _) ((q c).fs _)
    _ = K * M * ∑ c : Fin 3, Nsq μ κ (cl3 c s) ^ 2 + K * M ^ 2 * ∑ c, Nsq μ κ (cl3 c s) := by rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ _ := by gcongr

theorem UF_add (hμ : ∀ j, 0 ≤ μ j) (hκ : ∀ t, 0 ≤ κ t) (hK : 0 ≤ K) (hM : 0 ≤ M) (Y d) {l : ℝ}
    (h : Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) d ≤ l ^ 2) :
    UF q (Y + d) ≤ 8 * UF q Y + 8 * K * M * l ^ 4 + 2 * K * M ^ 2 * l ^ 2 := by
  rw [Nsq_cl] at h
  have N0 := fun c => Nsq_nonneg hμ hκ (cl3 c d)
  have a : ∑ c : Fin 3, Nsq μ κ (cl3 c d) ^ 2 ≤ (l ^ 2) ^ 2 := by
    refine (sum_sq_le_sq_sum_of_nonneg fun c _ => N0 c).trans ?_
    exact pow_le_pow_left₀ (sum_nonneg fun c _ => N0 c) h 2
  have pt : ∀ x y : ℝ, (x + y) ^ 4 + (x + y) ^ 2 ≤ 8 * (x ^ 4 + x ^ 2) + (8 * y ^ 4 + 2 * y ^ 2) := fun x y => by
    nlinarith [sq_nonneg (x - y), sq_nonneg (x ^ 2 - y ^ 2), sq_nonneg (x + y), sq_nonneg x, sq_nonneg (x * y), mul_nonneg (sq_nonneg (x - y)) (sq_nonneg (x + y)),
      mul_nonneg (sq_nonneg (x - y)) (sq_nonneg (x - y))]
  calc _ ≤ ∑ c : Fin 3, ∑ i, (8 * ((q c).f i (cl3 c Y) ^ 4 + (q c).f i (cl3 c Y) ^ 2) + (8 * (q c).f i (cl3 c d) ^ 4 + 2 * (q c).f i (cl3 c d) ^ 2)) := by
        unfold UF; exact sum_le_sum fun c _ => sum_le_sum fun i _ => by rw [cl_add, map_add]; exact pt _ _
    _ = 8 * UF q Y + ∑ c : Fin 3, (8 * ∑ i, (q c).f i (cl3 c d) ^ 4 + 2 * ∑ i, (q c).f i (cl3 c d) ^ 2) := by
        unfold UF; simp only [sum_add_distrib, mul_sum, mul_add]
    _ ≤ 8 * UF q Y + ∑ c : Fin 3, (8 * (K * M * Nsq μ κ (cl3 c d) ^ 2) + 2 * (K * M ^ 2 * Nsq μ κ (cl3 c d))) := by
        gcongr with c _
        · exact (q c).f4 _
        · exact (q c).fs _
    _ = 8 * UF q Y + (8 * K * M * ∑ c : Fin 3, Nsq μ κ (cl3 c d) ^ 2 + 2 * K * M ^ 2 * ∑ c, Nsq μ κ (cl3 c d)) := by
        rw [sum_add_distrib, mul_sum, mul_sum]; congr 2 <;> exact sum_congr rfl fun c _ => by ring
    _ ≤ 8 * UF q Y + (8 * K * M * (l ^ 2) ^ 2 + 2 * K * M ^ 2 * l ^ 2) := by gcongr
    _ = _ := by ring

theorem measurable_UF : Measurable (UF q) := by
  have mf : ∀ c i, Measurable ((q c).f i) := fun c i => ((q c).f i).continuous_of_finiteDimensional.measurable
  have mc := fun c => measurable_cl (J := J) (T := T) c
  unfold UF; fun_prop

theorem mom_UF (hμ : ∀ j, 0 < μ j) (hκ : ∀ t, 0 < κ t) (hK : 0 ≤ K) :
    ∫⁻ s, ENNReal.ofReal (UF q s) ∂nu3 μ κ ≤ ENNReal.ofReal (3 * (Fintype.card I' * (96 * K ^ 2 + 4 * K))) := by
  have mf : ∀ c i, Measurable ((q c).f i) := fun c i => ((q c).f i).continuous_of_finiteDimensional.measurable
  have mc := fun c => measurable_cl (J := J) (T := T) c
  have mm : ∀ (c : Fin 3) (i : I'), Measurable fun s : (J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)) → ℝ =>
      ENNReal.ofReal ((q c).f i (cl3 c s) ^ 4) + ENNReal.ofReal ((q c).f i (cl3 c s) ^ 2) := fun c i => by fun_prop
  calc _ = ∑ c : Fin 3, ∑ i, ∫⁻ s, (ENNReal.ofReal ((q c).f i (cl3 c s) ^ 4) + ENNReal.ofReal ((q c).f i (cl3 c s) ^ 2)) ∂nu3 μ κ := by
        simp only [← lintegral_finsetSum _ fun i _ => mm _ i]
        rw [← lintegral_finsetSum _ fun c _ => Finset.measurable_sum _ fun i _ => mm c i]
        refine lintegral_congr fun s => ?_
        unfold UF
        rw [ENNReal.ofReal_sum_of_nonneg fun c _ => by positivity]
        refine sum_congr rfl fun c _ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun c _ => by positivity]
        exact sum_congr rfl fun i _ => ENNReal.ofReal_add (by positivity) (by positivity)
    _ ≤ ∑ _c : Fin 3, ∑ _i : I', ENNReal.ofReal (96 * K ^ 2 + 4 * K) := sum_le_sum fun c _ => sum_le_sum fun i _ => by
        rw [lintegral_add_left (by fun_prop), ENNReal.ofReal_add (by positivity) (by positivity)]
        have := mom_lin hμ hκ c ((q c).f i) hK ((q c).f2 i)
        exact add_le_add this.2 this.1
    _ = _ := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
        congr 1; norm_num

end cubF

/-- Majorant of the supremum. -/
noncomputable def HF {μ : J → ℝ} {κ : T → ℝ} {K M : ℝ} (Q : Fin 3 → Bool → Cub μ κ I K M) (q : Fin 3 → Qua μ κ I' K M) (A τ σ : ℝ)
    (Y : (J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)) → ℝ) : ℝ :=
  216 * K * τ ^ 2 * GF Q Y + σ * (8 * UF q Y + K * M ^ 3)
    + 200 * Real.exp (Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) Y / 4 - cA K A * M ^ 3 / 8)

section
variable {μ : J → ℝ} {κ : T → ℝ} {K M A τ σ : ℝ} (Q : Fin 3 → Bool → Cub μ κ I K M) (q : Fin 3 → Qua μ κ I' K M)
variable (hμ : ∀ j, 0 < μ j) (hκ : ∀ t, 0 < κ t) (K1 : 1 ≤ K) (A1 : 1 ≤ A) (M1 : 1 ≤ M)
  (hτ : |τ| ≤ cS K A / M ^ 2) (σ0 : 0 ≤ σ) (hσ : σ ≤ cS K A / M ^ 4)
include hμ hκ K1 A1 M1 hτ σ0 hσ

theorem HF_nonneg (Y) : 0 ≤ HF Q q A τ σ Y := by
  unfold HF
  have a := GF_nonneg Q Y
  have b := UF_nonneg q Y
  have : 0 < M := by linarith
  positivity

theorem sup_pointF (s Y : (J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)) → ℝ)
    (hs : Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) s ≤ A * M ^ 3) :
    τ * PF Q s + σ * (UF q s + K * M ^ 3) - Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) (s - Y) / 2
      ≤ τ * PF Q Y + HF Q q A τ σ Y := by
  have hμ' := fun j => (hμ j).le
  have hκ' := fun j => (hκ j).le
  have M0 : 0 < M := by linarith
  have K0 : 0 < K := by linarith
  have A2 : A ^ 2 ≤ cA K A := by unfold cA; linarith
  have A4 : 1 ≤ cA K A := by unfold cA; nlinarith
  have A3 : A ≤ cA K A := by nlinarith
  have N0 := fun x => Nsq_nonneg (μ := fun p : J × Fin 3 => μ p.1) (κ := fun p : T × Fin 3 => κ p.1) (fun p => hμ' p.1) (fun p => hκ' p.1) x
  obtain ⟨n, hn⟩ : ∃ n, n = √(Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) Y) := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = √(Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) (s - Y)) := ⟨_, rfl⟩
  have n0 : 0 ≤ n := by rw [hn]; positivity
  have l0 : 0 ≤ l := by rw [hl]; positivity
  have n2 : n ^ 2 = Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) Y := by rw [hn]; exact Real.sq_sqrt (N0 _)
  have l2 : l ^ 2 = Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) (s - Y) := by rw [hl]; exact Real.sq_sqrt (N0 _)
  have GG0 := GF_nonneg Q Y
  have U0 := UF_nonneg q Y
  have eq0 : ∀ s' : (J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)) → ℝ, PF Q 0 = 0 := fun _ => by
    have := PF_neg Q 0; rw [neg_zero] at this; linarith
  have G0 : GF Q 0 = 0 := by unfold GF Cub.G Cub.g1 Cub.g2 Cub.g3; simp [show ∀ c, cl3 c (0 : (J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)) → ℝ) = 0 from fun c => by ext (j | j | t) <;> rfl]
  have Nz : Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) 0 ≤ 0 ^ 2 := by unfold Nsq; simp
  have Pn : ∀ x (r : ℝ), 0 ≤ r → Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) x ≤ r ^ 2 → |PF Q x| ≤ 6 * (K * √M * r ^ 3) := fun x r r0 h => by
    have := PF_incr Q hμ' hκ' K0.le M0.le 0 x le_rfl r0 Nz h
    rw [zero_add, eq0 0, G0] at this
    simpa using this
  rw [← l2]
  rcases le_or_gt (n ^ 2) (cA K A * M ^ 3) with h | h
  · obtain ⟨R, hR⟩ : ∃ R, R = √(cA K A * M ^ 3) := ⟨_, rfl⟩
    have R0 : 0 ≤ R := by rw [hR]; positivity
    have R2 : R ^ 2 = cA K A * M ^ 3 := by rw [hR]; exact Real.sq_sqrt (by positivity)
    have nR : n ≤ R := le_of_sq_le_sq (by rw [R2]; exact h) R0
    have lR : l ≤ 2 * R := by
      refine le_of_sq_le_sq ?_ (by positivity)
      have : Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) (s - Y) ≤ 2 * Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) s
          + 2 * Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) Y := by
        exact Nsq_sub (fun p => hμ' p.1) (fun p => hκ' p.1) s Y
      have a3 : A * M ^ 3 ≤ cA K A * M ^ 3 := by gcongr
      rw [l2, mul_pow, R2]; rw [n2] at h; linarith
    have p := PF_incr Q hμ' hκ' K0.le M0.le Y (s - Y) n0 l0 n2.ge l2.ge
    have u := UF_add q hμ' hκ' K0.le M0.le Y (s - Y) l2.ge
    rw [add_sub_cancel] at p u
    have e : 0 ≤ 200 * Real.exp (Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) Y / 4 - cA K A * M ^ 3 / 8) := by positivity
    refine (sup_near (c := cS K A) (p := PF Q Y) (g := GF Q Y) (u := UF q Y) K1 A4 M1 rfl hτ σ0 hσ n0 l0 GG0 R0 R2 nR lR ?_).trans (by unfold HF; linarith)
    have t1 : τ * PF Q s ≤ τ * PF Q Y + |τ| * |PF Q s - PF Q Y| := by
      have := le_abs_self (τ * (PF Q s - PF Q Y)); rw [abs_mul] at this; linarith
    have t2 := mul_le_mul_of_nonneg_left p (abs_nonneg τ)
    have t3 := mul_le_mul_of_nonneg_left u σ0
    linarith
  · have u := UF_le q hμ' hκ' K0.le M0.le s hs
    have ps := Pn s (√(A * M ^ 3)) (Real.sqrt_nonneg _) (by rw [Real.sq_sqrt (by positivity)]; exact hs)
    have := sup_far (c := cS K A) (p := PF Q Y) (q := PF Q s) (w := UF q s + K * M ^ 3) K1 A1 A2 M1 rfl hτ σ0 hσ n0 h (Pn Y n n0 n2.ge) ps (by linarith) le_rfl
    rw [n2] at this
    have b1 : 0 ≤ 216 * K * τ ^ 2 * GF Q Y := by positivity
    have b2 : 0 ≤ σ * (8 * UF q Y + K * M ^ 3) := by positivity
    unfold HF
    linarith [sq_nonneg l]

theorem mom_HF (cI : (Fintype.card I : ℝ) ≤ K * M ^ 3) (cI' : (Fintype.card I' : ℝ) ≤ K * M ^ 3)
    (cd : (Fintype.card ((J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3))) : ℝ) ≤ K * M ^ 3) :
    ∫⁻ Y, ENNReal.ofReal (HF Q q A τ σ Y) ∂nu3 μ κ ≤ ENNReal.ofReal (cN K / M) := by
  have M0 : 0 < M := by linarith
  have K0 : 0 < K := by linarith
  have c1 : cS K A ≤ 1 := by
    unfold cS; rw [div_le_one (by unfold cA; positivity)]
    have : 1 ≤ cA K A := by unfold cA; nlinarith
    nlinarith [one_le_mul_of_one_le_of_one_le K1 this]
  have M4 : 0 < M ^ 4 := by positivity
  have M2 : 0 < M ^ 2 := by positivity
  haveI := (marginals (μ := fun p : J × Fin 3 => μ p.1) (κ := fun p : T × Fin 3 => κ p.1) (fun p => hμ p.1) fun p => hκ p.1).1
  have a := mom_GF Q hμ hκ K0.le
  have b := mom_UF q hμ hκ K0.le
  have c := exp_N hμ hκ
  have mP := Finset.measurable_sum univ fun (c : Fin 3) _ => ((Q c true).measurable_G c (c + 1) (c + 2)).add ((Q c false).measurable_G c (c + 2) (c + 1))
  have mG : Measurable (GF Q) := mP
  have mU := measurable_UF q
  have mN : Measurable (Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1)) := by unfold Nsq; fun_prop
  have t2 : τ ^ 2 ≤ 1 / M ^ 4 := by
    have : |τ| ≤ 1 / M ^ 2 := hτ.trans (by gcongr)
    rw [← sq_abs]
    calc _ ≤ (1 / M ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
      _ = _ := by rw [div_pow, one_pow, ← pow_mul]
  have s2 : σ ≤ 1 / M ^ 4 := hσ.trans (by gcongr)
  have ex : (2 : ℝ) ^ Fintype.card ((J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3))) * Real.exp (-(cA K A * M ^ 3 / 8)) ≤ 1 / M := by
    have h2 : (2 : ℝ) ^ Fintype.card ((J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3))) ≤ Real.exp (K * M ^ 3) := by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc _ ≤ Real.exp 1 ^ Fintype.card ((J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3))) := pow_le_pow_left₀ (by norm_num) this _
        _ = Real.exp (Fintype.card ((J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)))) := by rw [← Real.exp_nat_mul, mul_one]
        _ ≤ _ := Real.exp_le_exp.2 cd
    have h3 : M * Real.exp (-M ^ 3) ≤ 1 := by
      have a1 := Real.add_one_le_exp (M ^ 3)
      have a2 : M ≤ M ^ 3 := le_self_pow₀ M1 (by norm_num)
      have a3 : Real.exp (-M ^ 3) * Real.exp (M ^ 3) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (-M ^ 3)]
    calc _ ≤ Real.exp (K * M ^ 3) * Real.exp (-(cA K A * M ^ 3 / 8)) := by gcongr
      _ ≤ Real.exp (-M ^ 3) := by
          rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
          unfold cA; nlinarith [mul_nonneg (sq_nonneg A) (pow_pos M0 3).le]
      _ ≤ _ := by rw [le_div_iff₀ M0]; linarith
  have r1 : 216 * K * τ ^ 2 * (6 * (16 * K ^ 2 + 32 * K ^ 3) * Fintype.card I) ≤ 216 * K * (6 * (16 * K ^ 2 + 32 * K ^ 3) * K) / M := by
    calc _ ≤ 216 * K * (1 / M ^ 4) * (6 * (16 * K ^ 2 + 32 * K ^ 3) * (K * M ^ 3)) := by gcongr
      _ = _ := by field_simp
  have r2 : σ * (8 * (3 * (Fintype.card I' * (96 * K ^ 2 + 4 * K))) + K * M ^ 3) ≤ (8 * (3 * (K * (96 * K ^ 2 + 4 * K))) + K) / M := by
    calc _ ≤ 1 / M ^ 4 * (8 * (3 * ((K * M ^ 3) * (96 * K ^ 2 + 4 * K))) + K * M ^ 3) := by gcongr
      _ = _ := by field_simp
  calc _ = ∫⁻ Y, (ENNReal.ofReal (216 * K * τ ^ 2) * ENNReal.ofReal (GF Q Y) + (ENNReal.ofReal (σ * 8) * ENNReal.ofReal (UF q Y) + ENNReal.ofReal (σ * (K * M ^ 3))))
        + ENNReal.ofReal (200 * Real.exp (-(cA K A * M ^ 3 / 8))) * ENNReal.ofReal (Real.exp (Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) Y / 4)) ∂nu3 μ κ := by
        refine lintegral_congr fun Y => ?_
        have g0 := GF_nonneg Q Y
        have u0 := UF_nonneg q Y
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        unfold HF
        rw [mul_assoc 200, ← Real.exp_add]
        rw [show -(cA K A * M ^ 3 / 8) + Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) Y / 4
          = Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) Y / 4 - cA K A * M ^ 3 / 8 by ring]
        ring
    _ ≤ (ENNReal.ofReal (216 * K * τ ^ 2) * ENNReal.ofReal (6 * (16 * K ^ 2 + 32 * K ^ 3) * Fintype.card I)
          + (ENNReal.ofReal (σ * 8) * ENNReal.ofReal (3 * (Fintype.card I' * (96 * K ^ 2 + 4 * K))) + ENNReal.ofReal (σ * (K * M ^ 3))))
        + ENNReal.ofReal (200 * Real.exp (-(cA K A * M ^ 3 / 8))) * ENNReal.ofReal (2 ^ Fintype.card ((J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)))) := by
        rw [lintegral_add_right _ (by fun_prop), lintegral_add_right _ (by fun_prop), lintegral_add_right _ (by fun_prop),
          lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop), lintegral_const, measure_univ, mul_one]
        gcongr
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have : cN K / M = 216 * K * (6 * (16 * K ^ 2 + 32 * K ^ 3) * K) / M + (8 * (3 * (K * (96 * K ^ 2 + 4 * K))) + K) / M + 200 * (1 / M) := by
          unfold cN; field_simp
        rw [this]
        linarith

theorem int_PF : Integrable (PF Q) (nu3 μ κ) ∧ ∫ Y, PF Q Y ∂nu3 μ κ = 0 := by
  have hμ' := fun j => (hμ j).le
  have hκ' := fun j => (hκ j).le
  have M0 : 0 < M := by linarith
  have K0 : 0 < K := by linarith
  have N0 := fun x => Nsq_nonneg (μ := fun p : J × Fin 3 => μ p.1) (κ := fun p : T × Fin 3 => κ p.1) (fun p => hμ' p.1) (fun p => hκ' p.1) x
  have ma : ∀ c s i, Measurable ((Q c s).a i) := fun c s i => ((Q c s).a i).continuous_of_finiteDimensional.measurable
  have mb : ∀ c s i, Measurable ((Q c s).b i) := fun c s i => ((Q c s).b i).continuous_of_finiteDimensional.measurable
  have mz : ∀ c s i, Measurable ((Q c s).z i) := fun c s i => ((Q c s).z i).continuous_of_finiteDimensional.measurable
  have mc := fun c => measurable_cl (J := J) (T := T) c
  have mP : Measurable (PF Q) := by unfold PF Cub.t; fun_prop
  have P0 : PF Q 0 = 0 := by have := PF_neg Q 0; rw [neg_zero] at this; linarith
  have G0 : GF Q 0 = 0 := by unfold GF Cub.G Cub.g1 Cub.g2 Cub.g3; simp [show ∀ c, cl3 c (0 : (J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)) → ℝ) = 0 from fun c => by ext (j | j | t) <;> rfl]
  have Nz : Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) 0 ≤ 0 ^ 2 := by unfold Nsq; simp
  have mN : Measurable (Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1)) := by unfold Nsq; fun_prop
  constructor
  · have i1 : Integrable (fun Y => Real.exp (Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) Y / 4)) (nu3 μ κ) := by
      refine ⟨by fun_prop, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x => (Real.exp_pos _).le)]
      exact (exp_N hμ hκ).trans_lt ENNReal.ofReal_lt_top
    refine (i1.const_mul (6 * (K * √M) * 200)).mono' mP.aestronglyMeasurable (.of_forall fun x => ?_)
    obtain ⟨r, hr⟩ : ∃ r, r = √(Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) x) := ⟨_, rfl⟩
    have r0 : 0 ≤ r := by rw [hr]; positivity
    have r2 : r ^ 2 = Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) x := by rw [hr]; exact Real.sq_sqrt (N0 _)
    have := PF_incr Q hμ' hκ' K0.le M0.le 0 x le_rfl r0 Nz r2.ge
    rw [zero_add, P0, G0] at this
    rw [← r2, Real.norm_eq_abs]
    have f := far_exp (sq_nonneg r)
    have f2 : Real.exp (r ^ 2 / 8) ≤ Real.exp (r ^ 2 / 4) := Real.exp_le_exp.2 (by nlinarith [sq_nonneg r])
    have f3 : r ^ 3 ≤ 200 * Real.exp (r ^ 2 / 4) := by nlinarith [sq_nonneg (r * (r - 1)), sq_nonneg r]
    calc |PF Q x| ≤ 6 * (K * √M) * r ^ 3 := by simpa [mul_assoc] using this
      _ ≤ 6 * (K * √M) * (200 * Real.exp (r ^ 2 / 4)) := by gcongr
      _ = _ := by ring
  · have sym : (nu3 μ κ).map (fun s => -s) = nu3 μ κ := by
      obtain ⟨Φ, h1, h2⟩ := whiten3 hμ hκ
      have mΦ : Measurable Φ := Φ.continuous_of_finiteDimensional.measurable
      have mg := measurable_gl (J := J) (T := T) mΦ
      have g : (gm ((J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)))).map (fun v => -v) = gm _ := by
        have := (measurePreserving_pi (fun _ : (J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)) => gaussianReal 0 1) (fun _ => gaussianReal 0 1)
          (f := fun _ x => -x) fun _ => ⟨measurable_neg, by simpa using gaussianReal_map_neg (μ := 0) (v := 1)⟩).map_eq
        exact this
      unfold nu3
      conv_rhs => rw [← h2, ← g]
      rw [← h2, Measure.map_map measurable_neg mg, Measure.map_map mg measurable_neg]
      congr 1; funext v
      simp only [Function.comp_apply]
      ext (⟨j, c⟩ | ⟨j, c⟩ | ⟨t, c⟩) <;> simp [gl, cl_neg]
    have h : ∫ Y, PF Q Y ∂nu3 μ κ = ∫ Y, PF Q (-Y) ∂nu3 μ κ := by
      conv_lhs => rw [← sym, integral_map measurable_neg.aemeasurable mP.aestronglyMeasurable]
    simp only [PF_neg Q, integral_neg] at h
    linarith

/-- **Norm of the kernel with exponential density.** -/
theorem exp_normF (cI : (Fintype.card I : ℝ) ≤ K * M ^ 3) (cI' : (Fintype.card I' : ℝ) ≤ K * M ^ 3)
    (cd : (Fintype.card ((J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3))) : ℝ) ≤ K * M ^ 3)
    (D : Set ((J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)) → ℝ))
    (hD : ∀ s ∈ D, Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) s ≤ A * M ^ 3)
    (F : ((J × Fin 3) ⊕ ((J × Fin 3) ⊕ (T × Fin 3)) → ℝ) → ℝ) {B : ℝ} (hB : ∀ s ∈ D, |F s| ≤ B)
    (hF : ∀ s ∈ D, F s ≤ τ * PF Q s + σ * (UF q s + K * M ^ 3)) (h k : (J × Fin 3 → ℝ) → ℝ≥0∞) (mh : Measurable h)
    (mk : Measurable k) (nh : ∫⁻ a, h a ^ 2 ∂muP (fun p : J × Fin 3 => μ p.1) ≤ 1) (nk : ∫⁻ a, k a ^ 2 ∂muP (fun p : J × Fin 3 => μ p.1) ≤ 1) :
    ∫⁻ s, h (fun j => s (.inl j)) * k (fun j => s (.inr (.inl j)))
        * D.indicator (fun s => ENNReal.ofReal (Real.exp (F s))) s ∂nu3 μ κ ≤ ENNReal.ofReal (Real.exp (cN K / M)) := by
  rcases D.eq_empty_or_nonempty with rfl | ne
  · simp
  haveI := ne.to_subtype
  refine (entropy_gauss (fun p : J × Fin 3 => hμ p.1) (fun p : T × Fin 3 => hκ p.1) D F hB h k mh mk nh nk).trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  obtain ⟨iP, P0⟩ := int_PF Q hμ hκ K1 A1 M1 hτ σ0 hσ
  have mH := mom_HF Q q hμ hκ K1 A1 M1 hτ σ0 hσ cI cI' cd
  have H0 := HF_nonneg Q q hμ hκ K1 A1 M1 hτ σ0 hσ
  have meH : Measurable (HF Q q A τ σ) := by
    have mP := Finset.measurable_sum univ fun (c : Fin 3) _ => ((Q c true).measurable_G c (c + 1) (c + 2)).add ((Q c false).measurable_G c (c + 2) (c + 1))
    have mG : Measurable (GF Q) := mP
    have mU := measurable_UF q
    unfold HF Nsq; fun_prop
  have iH : Integrable (HF Q q A τ σ) (nu3 μ κ) := ⟨meH.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (.of_forall H0)]; exact mH.trans_lt ENNReal.ofReal_lt_top⟩
  have c0 : 0 ≤ cN K / M := by unfold cN; positivity
  have IH : ∫ Y, HF Q q A τ σ Y ∂nu3 μ κ ≤ cN K / M := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall H0) meH.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal c0 mH
  have pt : ∀ Y, (⨆ s : D, (F s - Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) (s - Y) / 2)) ≤ τ * PF Q Y + HF Q q A τ σ Y := fun Y =>
    ciSup_le fun s => (sub_le_sub_right (hF s s.2) _).trans (sup_pointF Q q hμ hκ K1 A1 M1 hτ σ0 hσ s Y (hD s s.2))
  by_cases iS : Integrable (fun Y => ⨆ s : D, (F s - Nsq (fun p : J × Fin 3 => μ p.1) (fun p : T × Fin 3 => κ p.1) (s - Y) / 2)) (nu3 μ κ)
  · refine (integral_mono iS ((iP.const_mul τ).add iH) pt).trans ?_
    refine (integral_add (iP.const_mul τ) iH).le.trans ?_
    rw [integral_const_mul, P0, mul_zero, zero_add]; exact IH
  · exact (integral_undef iS).le.trans c0

end

end P4
