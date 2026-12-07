module

public import BerryEsseen.Analysis.HankelAndCubicLoss
public import BerryEsseen.Certificates.GapAndCentralCerts
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Zero-bias density, gap potentials, negative-gap charge, and central rectangle

This file formalizes the measure-theoretic gap calculus from `sections/core.tex`
(Theorem `j:core:defect`, lines 176–239 and bounded-gap estimates, lines 290–298)
and `sections/acquisition.tex` (Lemma `mat:gap-potential`, lines 297–314;
certified gap rules `j:local:moments`(b)–(c), lines 374–440; and
Lemma `j:local:entry201:central` (`Complete central rectangle`), lines 442–454):

1. **Zero-bias density `τ(t) = E[X 1_{X ≥ t}]` (`zeroBiasDensity P t`):**
   - centering identity `τ(t) = ∫_{x < t} (-x) dP` for every `t : ℝ` (including atoms),
   - `τ(0) = m = halfAbsMean P`, `0 ≤ τ(t) ≤ m` everywhere,
   - constancy `τ(t) = τ(v)` across `t ∈ (u, v]` on every open support gap
     `P(Set.Ioo u v) = 0`, unaffected by endpoint atoms at `u` or `v`,
   - signwise Fubini/Tonelli theorems (`pos_tail_tonelli`, `neg_tail_tonelli`) and
     exact moment identities:
     `∫ τ = 1`, `2 ∫ |t| τ(t) dt = ρ`, `2 ∫ t τ(t) dt = γ`,
     `3 ∫ t^2 τ(t) dt = μ_4`, `4 ∫ |t|^3 τ(t) dt = η_5`, and outer-tail identities
     for `T_±` and `T_± - 2 A_± R_±`.
2. **Lemma `mat:gap-potential` (`FiniteGapFamily`):**
   - general nonnegative kernel form `∑_i τ_i F_i ≤ ∫_T τ(t) g(t) dt`,
   - positive potential form on `[b, R]` (`0 ≤ b ≤ R`, `∀ᵐ x ∂P, 0 < x → x ≤ R`)
     via a clamped continuous derivative extension so `K'` need only be nonnegative
     on `[b, R]` (essential for `K_{R,r}` in `C49`),
   - reflected negative potential form on `[-R, -a]` (`0 ≤ a ≤ R`).
3. **Theorem `j:core:defect` gap bounds and central-gap licensing (`j:local:moments`(b)):**
   - without a zero-crossing gap (`∀ i, 0 ≤ u_i ∨ v_i ≤ 0`, e.g. when `0 ∈ supp P`),
     `gapJ G ≤ ρ` and `D ≥ (√10 - 1) ρ`,
   - unconditionally for every finite family of disjoint open support gaps,
     `gapJ G ≤ ρ + 2 m ≤ ρ + 1` and `D = (3 + √10) ρ - γ - 3 gapJ G ≥ 0`,
     plus `1 / (2 ρ) ≤ m ≤ 1 / 2` and `D < 2 → T_+ + T_- ≤ D / 2 ∧ √(2 - D) ≤ A + B`,
   - compact-support bounds `gapJ G ≤ 2 R`, `|gapJ1 G| ≤ R gapJ G / 2`,
     `|gapJ2 G| ≤ R^2 gapJ G / 2`.
4. **Unlicensed gap bounds (`C46`–`C48`, `j:local:mom:gap-signs`) and negative-gap
   charge (`C49`–`C50`, `j:local:mom:oldgap`):**
   - `-μ_4 / 6 ≤ gapJ1 G ≤ μ_4 / 2` and `-3 * gapJ2 G ≤ η_5 / 4`,
   - `3 (ρ gapJ1 G - gapJ2 G) ≤ (3/8) ρ^2 gapJ G + (3/2) Γ (ρ - γ)` for any upper
     bound `Γ` on `max(K_{R,r}(v)/v^2, 0)` across `v ∈ [r, R]`,
   - universal specialization `(3/8) ρ^2 gapJ G + (15/4) (ρ - γ)` across `1 ≤ R ≤ 6`
     and `1 ≤ ρ`.
5. **Central and outer gap bounds after licensing (`j:core:outer-gaps`,
   `j:local:mom:outer`, and Lemma `j:local:entry201:central`):**
   - `gapJ G_pos ≤ T_+ - 2 B R_+` and `gapJ G_neg ≤ T_- - 2 A R_-`,
   - `-R T_- / 2 ≤ J_{1,o} ≤ R T_+ / 2` (and `-(75/104) d_o ≤ J_{1,o} ≤ (3/2) d_o`
     for `R ≤ 6`),
   - completed-square outer charge
     `3 (ρ J_{1,o} - J_{2,o}) ≤ (3/8) ((ρ - B)_+^2 T_+ + (R - ρ)^2 T_-)`,
   - unconditional central `J_{1,c}` bound
     `m * P_1(A, B) ≤ max (1 / 3) ((2 - 3 l) / (6 l (1 - l)))` for `0 < l ≤ P(X > 0)`,
   - cell-box bounds `m ≤ √(p (1 - p))`, `B ≤ √((1 - l) / l)`, `A ≤ √(u / (1 - u))`,
   - measure-level **Lemma `j:local:entry201:central` (`Complete central rectangle`)**:
     `ρ J_{1,c} - J_{2,c} ≤ centralEnvelopeG A_l A_u B_l B_u m_l m_u ρ`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace BerryEsseen

private theorem integral_lin2 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ : α → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (c₁ c₂ : ℝ) :
    (∫ x, (c₁ * f₁ x + c₂ * f₂ x) ∂μ) =
      c₁ * (∫ x, f₁ x ∂μ) + c₂ * (∫ x, f₂ x ∂μ) := by
  rw [integral_add (h₁.const_mul c₁) (h₂.const_mul c₂),
    integral_const_mul, integral_const_mul]

private theorem integral_lin3 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ f₃ : α → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ)
    (c₁ c₂ c₃ : ℝ) :
    (∫ x, (c₁ * f₁ x + c₂ * f₂ x + c₃ * f₃ x) ∂μ) =
      c₁ * (∫ x, f₁ x ∂μ) + c₂ * (∫ x, f₂ x ∂μ) + c₃ * (∫ x, f₃ x ∂μ) := by
  have h12 : Integrable (fun x => c₁ * f₁ x + c₂ * f₂ x) μ :=
    (h₁.const_mul c₁).add (h₂.const_mul c₂)
  rw [integral_add h12 (h₃.const_mul c₃),
    integral_add (h₁.const_mul c₁) (h₂.const_mul c₂),
    integral_const_mul, integral_const_mul, integral_const_mul]

/-- `halfAbsMean P ≥ 0` for every probability measure `P`. -/
theorem halfAbsMean_nonneg (P : ProbabilityMeasure ℝ) : 0 ≤ halfAbsMean P :=
  setIntegral_nonneg measurableSet_Ioi fun _ hx => (Set.mem_Ioi.mp hx).le

/-- `2 * halfAbsMean P ≤ 1` for every standardized law (`sections/core.tex`, line 145). -/
theorem StandardizedLaw.two_mul_halfAbsMean_le_one {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) : 2 * halfAbsMean P ≤ 1 := by
  linarith [hP.four_mul_halfAbsMean_sq_le.2]

/-- `1 ≤ thirdAbsoluteMoment P` for every standardized law (`Lemma j:core:moments`). -/
theorem StandardizedLaw.one_le_thirdAbsoluteMoment {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) : 1 ≤ thirdAbsoluteMoment P := by
  have h := hP.rho_ge_of_beta
  set β := signedSecondMoment P
  have hβ_lt : |β| < 1 := hP.abs_signedSecondMoment_lt_one
  have h1mβ2 : 0 < 1 - β ^ 2 := by nlinarith [sq_abs β, abs_nonneg β]
  have hsqrt_pos : 0 < Real.sqrt (1 - β ^ 2) := Real.sqrt_pos.mpr h1mβ2
  have hsqrt_le : Real.sqrt (1 - β ^ 2) ≤ 1 := by
    calc Real.sqrt (1 - β ^ 2)
        ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg β])
      _ = 1 := Real.sqrt_one
  have h1 : 1 ≤ (1 + β ^ 2) / Real.sqrt (1 - β ^ 2) := by
    rw [one_le_div hsqrt_pos]
    nlinarith [sq_nonneg β]
  exact h1.trans h

/-- **`γ + 6 * m ≤ √10 * ρ` (`Theorem j:core:defect`, `sections/core.tex`, line 193):**
Cauchy–Schwarz on `γ^2 + 4 * m^2 ≤ ρ^2` via `10 * (γ^2 + 4 m^2) - (γ + 6 m)^2 = (3 γ - 2 m)^2`. -/
theorem StandardizedLaw.gamma_add_six_halfAbsMean_le_sqrt10_rho {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    thirdSignedMoment P + 6 * halfAbsMean P ≤ Real.sqrt 10 * thirdAbsoluteMoment P := by
  set γ := thirdSignedMoment P
  set m := halfAbsMean P
  set ρ := thirdAbsoluteMoment P
  have hcirc := hP.circle_inequality
  have hs10_sq : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hsq : (γ + 6 * m) ^ 2 ≤ (Real.sqrt 10 * ρ) ^ 2 := by
    calc (γ + 6 * m) ^ 2
        = 10 * (γ ^ 2 + 4 * m ^ 2) - (3 * γ - 2 * m) ^ 2 := by ring
      _ ≤ 10 * ρ ^ 2 := by nlinarith [sq_nonneg (3 * γ - 2 * m)]
      _ = (Real.sqrt 10 * ρ) ^ 2 := by rw [mul_pow, hs10_sq]
  have hrhs_nn : 0 ≤ Real.sqrt 10 * ρ :=
    mul_nonneg (Real.sqrt_nonneg 10) (thirdAbsoluteMoment_nonneg P)
  nlinarith [sq_nonneg (γ + 6 * m - Real.sqrt 10 * ρ)]

/-! ## Zero-bias density `τ(t) = E[X 1_{X ≥ t}]` -/

/-- Unnormalized zero-bias density `τ(t) = E[X 1_{X ≥ t}] = ∫_{x ≥ t} x dP`
(`sections/core.tex`, line 176; `sections/acquisition.tex`, line 298). -/
def zeroBiasDensity (P : ProbabilityMeasure ℝ) (t : ℝ) : ℝ :=
  ∫ x in Set.Ici t, x ∂(P : Measure ℝ)

/-- Centering identity `τ(t) = ∫_{x < t} (-x) dP` for every `t : ℝ` (including atoms). -/
theorem StandardizedLaw.zeroBiasDensity_eq_neg_Iio {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (t : ℝ) :
    zeroBiasDensity P t = ∫ x in Set.Iio t, (-x) ∂(P : Measure ℝ) := by
  have hsum := integral_add_compl (s := Set.Ici t) measurableSet_Ici hP.integrable_id
  rw [compl_Ici, hP.mean_zero] at hsum
  change zeroBiasDensity P t + ∫ x in Set.Iio t, x ∂(P : Measure ℝ) = 0 at hsum
  rw [integral_neg]
  linarith

/-- Helper: if `f 0 = 0`, integrating `f` on `Set.Ici 0` agrees with `Set.Ioi 0`. -/
private theorem setIntegral_Ici_zero_eq_Ioi_of_zero {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf0 : f 0 = 0) :
    (∫ x in Set.Ici (0 : ℝ), f x ∂μ) = ∫ x in Set.Ioi (0 : ℝ), f x ∂μ := by
  rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ioi]
  congr 1
  funext x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h1 : x ∉ Set.Ici (0 : ℝ) := not_le.mpr hx
    have h2 : x ∉ Set.Ioi (0 : ℝ) := not_lt.mpr hx.le
    rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  · have h1 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := le_rfl
    have h2 : (0 : ℝ) ∉ Set.Ioi (0 : ℝ) := not_lt.mpr le_rfl
    rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, hf0]
  · have h1 : x ∈ Set.Ici (0 : ℝ) := hx.le
    have h2 : x ∈ Set.Ioi (0 : ℝ) := hx
    rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]

/-- Helper: if `f 0 = 0`, integrating `f` on `Set.Iic 0` agrees with `Set.Iio 0`. -/
private theorem setIntegral_Iic_zero_eq_Iio_of_zero {μ : Measure ℝ} {f : ℝ → ℝ}
    (hf0 : f 0 = 0) :
    (∫ x in Set.Iic (0 : ℝ), f x ∂μ) = ∫ x in Set.Iio (0 : ℝ), f x ∂μ := by
  rw [← setIntegral_compl_Ioi_eq_Iio_of_zero hf0, compl_Ioi]

/-- `τ(0) = halfAbsMean P` (even when `P({0}) > 0`). -/
theorem zeroBiasDensity_zero (P : ProbabilityMeasure ℝ) :
    zeroBiasDensity P 0 = halfAbsMean P :=
  setIntegral_Ici_zero_eq_Ioi_of_zero rfl

/-- For every `t : ℝ`, `0 ≤ τ(t) ≤ halfAbsMean P` (`sections/core.tex`, line 179). -/
theorem StandardizedLaw.zeroBiasDensity_bounds {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (t : ℝ) :
    0 ≤ zeroBiasDensity P t ∧ zeroBiasDensity P t ≤ halfAbsMean P := by
  by_cases ht : 0 ≤ t
  · refine ⟨?_, ?_⟩
    · unfold zeroBiasDensity
      exact setIntegral_nonneg measurableSet_Ici fun x hx => ht.trans hx
    · rcases eq_or_lt_of_le ht with rfl | ht_pos
      · rw [zeroBiasDensity_zero]
      · unfold zeroBiasDensity halfAbsMean
        refine setIntegral_mono_set hP.integrable_id.integrableOn ?_ ?_
        · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
          exact Filter.Eventually.of_forall fun x hx => (Set.mem_Ioi.mp hx).le
        · exact Filter.Eventually.of_forall fun x hx => lt_of_lt_of_le ht_pos hx
  · have ht_neg : t < 0 := not_le.mp ht
    rw [hP.zeroBiasDensity_eq_neg_Iio t, ← hP.integral_neg_Iio_eq_halfAbsMean]
    refine ⟨?_, ?_⟩
    · refine setIntegral_nonneg measurableSet_Iio fun x hx => ?_
      have hx' : x < t := hx
      linarith
    · refine setIntegral_mono_set hP.integrable_id.neg.integrableOn ?_ ?_
      · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Iio]
        exact Filter.Eventually.of_forall fun x hx => by
          show (0 : ℝ) ≤ -x
          have hx' : x < 0 := hx
          linarith
      · exact Filter.Eventually.of_forall fun x hx => lt_trans hx ht_neg

theorem StandardizedLaw.zeroBiasDensity_nonneg {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (t : ℝ) : 0 ≤ zeroBiasDensity P t :=
  (hP.zeroBiasDensity_bounds t).1

theorem StandardizedLaw.zeroBiasDensity_le_halfAbsMean {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (t : ℝ) : zeroBiasDensity P t ≤ halfAbsMean P :=
  (hP.zeroBiasDensity_bounds t).2

/-- **Constancy of `τ` on open support gaps (unaffected by endpoint atoms):**
if `P(Set.Ioo u v) = 0`, then `zeroBiasDensity P t = zeroBiasDensity P v` for every
`t ∈ Set.Ioc u v`. -/
theorem zeroBiasDensity_eq_on_gap {P : ProbabilityMeasure ℝ} {u v t : ℝ}
    (hgap : (P : Measure ℝ) (Set.Ioo u v) = 0) (ht : t ∈ Set.Ioc u v) :
    zeroBiasDensity P t = zeroBiasDensity P v := by
  rcases eq_or_lt_of_le ht.2 with rfl | htv
  · rfl
  · unfold zeroBiasDensity
    have hunion : Set.Ici t = Set.Ico t v ∪ Set.Ici v := (Ico_union_Ici_eq_Ici htv.le).symm
    have hsub : Set.Ico t v ⊆ Set.Ioo u v := fun x hx => ⟨lt_of_lt_of_le ht.1 hx.1, hx.2⟩
    have hnull : (P : Measure ℝ) (Set.Ico t v) = 0 := measure_mono_null hsub hgap
    have hzero : ∀ᵐ x ∂((P : Measure ℝ).restrict (Set.Ico t v)), x = 0 := by
      rw [Measure.restrict_eq_zero.mpr hnull]
      simp
    rw [hunion, Set.union_comm, integral_union_eq_left_of_ae hzero]

/-- If `0 ≤ A`, `0 ≤ B`, and `P(Set.Ioo (-A) B) = 0`, then `zeroBiasDensity P B = halfAbsMean P`
and `zeroBiasDensity P t = halfAbsMean P` across `t ∈ Set.Ioc (-A) B`. -/
theorem zeroBiasDensity_eq_halfAbsMean_on_central_gap {P : ProbabilityMeasure ℝ}
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hgap : (P : Measure ℝ) (Set.Ioo (-A) B) = 0) :
    zeroBiasDensity P B = halfAbsMean P ∧
      ∀ t ∈ Set.Ioc (-A) B, zeroBiasDensity P t = halfAbsMean P := by
  have hB_eq : zeroBiasDensity P B = halfAbsMean P := by
    rcases eq_or_lt_of_le hB with rfl | hB_pos
    · exact zeroBiasDensity_zero P
    · unfold zeroBiasDensity halfAbsMean
      have hunion : Set.Ioi (0 : ℝ) = Set.Ioo 0 B ∪ Set.Ici B := by
        ext x
        simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
        constructor
        · intro hx
          rcases lt_or_ge x B with hlt | hge
          · exact Or.inl ⟨hx, hlt⟩
          · exact Or.inr hge
        · rintro (⟨hx, _⟩ | hge)
          · exact hx
          · exact lt_of_lt_of_le hB_pos hge
      have hsub : Set.Ioo 0 B ⊆ Set.Ioo (-A) B :=
        fun x hx => ⟨lt_of_le_of_lt (by linarith) hx.1, hx.2⟩
      have hnull : (P : Measure ℝ) (Set.Ioo 0 B) = 0 := measure_mono_null hsub hgap
      have hzero : ∀ᵐ x ∂((P : Measure ℝ).restrict (Set.Ioo 0 B)), x = 0 := by
        rw [Measure.restrict_eq_zero.mpr hnull]
        simp
      rw [hunion, Set.union_comm, integral_union_eq_left_of_ae hzero]
  refine ⟨hB_eq, fun t ht => ?_⟩
  rw [zeroBiasDensity_eq_on_gap hgap ht, hB_eq]

/-- Equivalence between `P(Set.Ioo (-A) B) = 0` and `∀ᵐ x ∂P, x ≤ -A ∨ B ≤ x`. -/
theorem measure_Ioo_eq_zero_iff_ae_le_or_ge {P : ProbabilityMeasure ℝ} {A B : ℝ} :
    (P : Measure ℝ) (Set.Ioo (-A) B) = 0 ↔ ∀ᵐ x ∂(P : Measure ℝ), x ≤ -A ∨ B ≤ x := by
  rw [measure_eq_zero_iff_ae_notMem]
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Set.mem_Ioo, not_and_or, not_lt]

/-! ## Signwise Fubini/Tonelli theorems and moment identities -/

/-- **Positive-tail Tonelli identity (`Lemma mat:gap-potential`, `sections/acquisition.tex`, line 312):**
for `0 ≤ b` and `g : ℝ → ℝ` continuous and nonnegative on `[b, ∞)` with
`x ↦ x * ∫_b^x g` integrable on `[b, ∞)` under `P`, `t ↦ τ(t) * g(t)` is Lebesgue-integrable
on `(b, ∞)` and `∫_{t > b} τ(t) g(t) dt = ∫_{x ≥ b} x (∫_b^x g) dP`. -/
theorem StandardizedLaw.pos_tail_tonelli {P : ProbabilityMeasure ℝ}
    (_hP : StandardizedLaw P) {b : ℝ} (hb : 0 ≤ b) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Ici b)) (hg_nn : ∀ t, b ≤ t → 0 ≤ g t)
    (hint : IntegrableOn (fun x : ℝ => x * ∫ t in b..x, g t) (Set.Ici b) (P : Measure ℝ)) :
    IntegrableOn (fun t : ℝ => zeroBiasDensity P t * g t) (Set.Ioi b) volume ∧
      (∫ t in Set.Ioi b, zeroBiasDensity P t * g t) =
        ∫ x in Set.Ici b, (x * ∫ t in b..x, g t) ∂(P : Measure ℝ) := by
  set μX : Measure ℝ := (P : Measure ℝ).restrict (Set.Ici b)
  set μT : Measure ℝ := volume.restrict (Set.Ioi b)
  set g₁ : ℝ → ℝ := fun t => g (max t b)
  have hg₁_cont : Continuous g₁ :=
    hg_cont.comp_continuous (continuous_id.max continuous_const) fun t => le_max_right t b
  have hg₁_nn : ∀ t, 0 ≤ g₁ t := fun t => hg_nn (max t b) (le_max_right t b)
  set S : Set (ℝ × ℝ) := {z : ℝ × ℝ | z.2 ≤ z.1}
  have hS_meas : MeasurableSet S := isClosed_le continuous_snd continuous_fst |>.measurableSet
  set F : ℝ × ℝ → ℝ := S.indicator (fun z => z.1 * g₁ z.2)
  have hF_meas : AEStronglyMeasurable F (μX.prod μT) :=
    ((continuous_fst.mul (hg₁_cont.comp continuous_snd)).stronglyMeasurable.indicator
      hS_meas).aestronglyMeasurable
  -- Inner `t`-slice for `x ≥ b`:
  have hslice_X : ∀ x : ℝ, b ≤ x →
      Integrable (fun t => F (x, t)) μT ∧
        (∫ t, ‖F (x, t)‖ ∂μT) = x * ∫ t in b..x, g t ∧
        (∫ t, F (x, t) ∂μT) = x * ∫ t in b..x, g t := by
    intro x hbx
    have hx0 : 0 ≤ x := hb.trans hbx
    have hF_eq : (fun t => F (x, t)) = (Set.Iic x).indicator (fun t => x * g₁ t) := by
      funext t
      dsimp [F, S]
      by_cases htx : t ≤ x
      · have hm1 : (x, t) ∈ {z : ℝ × ℝ | z.2 ≤ z.1} := htx
        have hm2 : t ∈ Set.Iic x := htx
        rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2]
      · have hm1 : (x, t) ∉ {z : ℝ × ℝ | z.2 ≤ z.1} := htx
        have hm2 : t ∉ Set.Iic x := htx
        rw [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2]
    have hint_Ioc : IntegrableOn (fun t => x * g₁ t) (Set.Ioc b x) volume :=
      ((hg₁_cont.const_mul x).intervalIntegrable b x).1
    have hint_ind : Integrable ((Set.Iic x).indicator (fun t => x * g₁ t)) μT := by
      rw [integrable_indicator_iff measurableSet_Iic]
      dsimp [IntegrableOn, μT]
      rw [Measure.restrict_restrict measurableSet_Iic, Set.Iic_inter_Ioi]
      exact hint_Ioc
    rw [hF_eq]
    have hval : (∫ t, (Set.Iic x).indicator (fun t => x * g₁ t) t ∂μT) =
        x * ∫ t in b..x, g t := by
      rw [integral_indicator measurableSet_Iic]
      dsimp [μT]
      rw [Measure.restrict_restrict measurableSet_Iic, Set.Iic_inter_Ioi]
      have hcongr : EqOn (fun t => x * g₁ t) (fun t => x * g t) (Set.Ioc b x) := by
        intro t ht
        dsimp [g₁]
        rw [max_eq_left ht.1.le]
      rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
        ← intervalIntegral.integral_of_le hbx, intervalIntegral.integral_const_mul]
    have hnorm : (∫ t, ‖(Set.Iic x).indicator (fun t => x * g₁ t) t‖ ∂μT) =
        ∫ t, (Set.Iic x).indicator (fun t => x * g₁ t) t ∂μT := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      dsimp only
      rw [Real.norm_eq_abs, abs_of_nonneg]
      by_cases htx : t ≤ x
      · have hm : t ∈ Set.Iic x := htx
        rw [Set.indicator_of_mem hm]
        exact mul_nonneg hx0 (hg₁_nn t)
      · have hm : t ∉ Set.Iic x := htx
        rw [Set.indicator_of_notMem hm]
    exact ⟨hint_ind, hnorm.trans hval, hval⟩
  have hF_int : Integrable F (μX.prod μT) := by
    rw [integrable_prod_iff hF_meas]
    have hae : ∀ᵐ x ∂μX, b ≤ x := by
      rw [ae_restrict_iff' measurableSet_Ici]
      exact Filter.Eventually.of_forall fun _ hx => hx
    refine ⟨hae.mono fun x hbx => (hslice_X x hbx).1, ?_⟩
    refine hint.congr_fun_ae ?_
    exact hae.mono fun x hbx => ((hslice_X x hbx).2.1).symm
  -- Inner `x`-slice for `t > b`:
  have hslice_T : ∀ t : ℝ, b < t →
      (∫ x, F (x, t) ∂μX) = zeroBiasDensity P t * g t := by
    intro t hbt
    have hF_eq : (fun x => F (x, t)) = (Set.Ici t).indicator (fun x => x * g t) := by
      funext x
      dsimp [F, S, g₁]
      by_cases htx : t ≤ x
      · have hm1 : (x, t) ∈ {z : ℝ × ℝ | z.2 ≤ z.1} := htx
        have hm2 : x ∈ Set.Ici t := htx
        rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2, max_eq_left hbt.le]
      · have hm1 : (x, t) ∉ {z : ℝ × ℝ | z.2 ≤ z.1} := htx
        have hm2 : x ∉ Set.Ici t := htx
        rw [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2]
    rw [hF_eq, integral_indicator measurableSet_Ici]
    dsimp [μX]
    have hinter : Set.Ici t ∩ Set.Ici b = Set.Ici t :=
      Set.inter_eq_left.mpr fun x hx => hbt.le.trans hx
    rw [Measure.restrict_restrict measurableSet_Ici, hinter, integral_mul_const]
    rfl
  have hae_T : ∀ᵐ t ∂μT, b < t := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact Filter.Eventually.of_forall fun _ ht => ht
  have hint_T : IntegrableOn (fun t : ℝ => zeroBiasDensity P t * g t) (Set.Ioi b) volume := by
    refine hF_int.integral_prod_right.congr ?_
    exact hae_T.mono fun t hbt => hslice_T t hbt
  refine ⟨hint_T, ?_⟩
  have hswap := (integral_integral_swap (μ := μX) (ν := μT) (f := fun x t => F (x, t)) hF_int).symm
  have hlhs : (∫ t, (∫ x, F (x, t) ∂μX) ∂μT) =
      ∫ t in Set.Ioi b, zeroBiasDensity P t * g t :=
    integral_congr_ae (hae_T.mono fun t hbt => hslice_T t hbt)
  have hae_X : ∀ᵐ x ∂μX, b ≤ x := by
    rw [ae_restrict_iff' measurableSet_Ici]
    exact Filter.Eventually.of_forall fun _ hx => hx
  have hrhs : (∫ x, (∫ t, F (x, t) ∂μT) ∂μX) =
      ∫ x in Set.Ici b, (x * ∫ t in b..x, g t) ∂(P : Measure ℝ) :=
    integral_congr_ae (hae_X.mono fun x hbx => (hslice_X x hbx).2.2)
  rw [hlhs, hrhs] at hswap
  exact hswap

/-- **Negative-tail Tonelli identity (`Lemma mat:gap-potential`, `sections/acquisition.tex`, line 312):**
for `0 ≤ a` and `g : ℝ → ℝ` continuous and nonnegative on `[a, ∞)` with
`x ↦ (-x) * ∫_a^{-x} g` integrable on `(-∞, -a]` under `P`,
`t ↦ τ(t) * g(-t)` is Lebesgue-integrable on `(-∞, -a)` (and `(-∞, -a]`) and
`∫_{t < -a} τ(t) g(-t) dt = ∫_{x ≤ -a} (-x) (∫_a^{-x} g) dP` (exact even with atoms). -/
theorem StandardizedLaw.neg_tail_tonelli {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {a : ℝ} (ha : 0 ≤ a) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Ici a)) (hg_nn : ∀ u, a ≤ u → 0 ≤ g u)
    (hint : IntegrableOn (fun x : ℝ => (-x) * ∫ u in a..(-x), g u)
      (Set.Iic (-a)) (P : Measure ℝ)) :
    IntegrableOn (fun t : ℝ => zeroBiasDensity P t * g (-t)) (Set.Iio (-a)) volume ∧
      (∫ t in Set.Iio (-a), zeroBiasDensity P t * g (-t)) =
        ∫ x in Set.Iic (-a), ((-x) * ∫ u in a..(-x), g u) ∂(P : Measure ℝ) := by
  set Q := reflectedLaw P
  have emb_neg : MeasurableEmbedding (fun x : ℝ => -x) :=
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  have hpre_Ici : (fun x : ℝ => -x) ⁻¹' Set.Ici a = Set.Iic (-a) := by
    ext x; simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_Iic, le_neg]
  have hint_Q : IntegrableOn (fun y : ℝ => y * ∫ u in a..y, g u)
      (Set.Ici a) (Q : Measure ℝ) := by
    rw [show (Q : Measure ℝ) = Measure.map (fun x : ℝ => -x) (P : Measure ℝ) from reflectedLaw_coe P]
    rw [emb_neg.integrableOn_map_iff, hpre_Ici]
    exact hint
  set μY : Measure ℝ := (Q : Measure ℝ).restrict (Set.Ici a)
  set μU : Measure ℝ := volume.restrict (Set.Ioi a)
  set g₁ : ℝ → ℝ := fun u => g (max u a)
  have hg₁_cont : Continuous g₁ :=
    hg_cont.comp_continuous (continuous_id.max continuous_const) fun u => le_max_right u a
  have hg₁_nn : ∀ u, 0 ≤ g₁ u := fun u => hg_nn (max u a) (le_max_right u a)
  set S : Set (ℝ × ℝ) := {z : ℝ × ℝ | z.2 < z.1}
  have hS_meas : MeasurableSet S := isOpen_lt continuous_snd continuous_fst |>.measurableSet
  set F : ℝ × ℝ → ℝ := S.indicator (fun z => z.1 * g₁ z.2)
  have hF_meas : AEStronglyMeasurable F (μY.prod μU) :=
    ((continuous_fst.mul (hg₁_cont.comp continuous_snd)).stronglyMeasurable.indicator
      hS_meas).aestronglyMeasurable
  -- Inner `u`-slice for `y ≥ a` (uses `integral_Ioc_eq_integral_Ioo` on `volume`!):
  have hslice_Y : ∀ y : ℝ, a ≤ y →
      Integrable (fun u => F (y, u)) μU ∧
        (∫ u, ‖F (y, u)‖ ∂μU) = y * ∫ u in a..y, g u ∧
        (∫ u, F (y, u) ∂μU) = y * ∫ u in a..y, g u := by
    intro y hay
    have hy0 : 0 ≤ y := ha.trans hay
    have hF_eq : (fun u => F (y, u)) = (Set.Iio y).indicator (fun u => y * g₁ u) := by
      funext u
      dsimp [F, S]
      by_cases huy : u < y
      · have hm1 : (y, u) ∈ {z : ℝ × ℝ | z.2 < z.1} := huy
        have hm2 : u ∈ Set.Iio y := huy
        rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2]
      · have hm1 : (y, u) ∉ {z : ℝ × ℝ | z.2 < z.1} := huy
        have hm2 : u ∉ Set.Iio y := huy
        rw [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2]
    have hint_Ioo : IntegrableOn (fun u => y * g₁ u) (Set.Ioo a y) volume :=
      (((hg₁_cont.const_mul y).intervalIntegrable a y).1).mono_set Set.Ioo_subset_Ioc_self
    have hint_ind : Integrable ((Set.Iio y).indicator (fun u => y * g₁ u)) μU := by
      rw [integrable_indicator_iff measurableSet_Iio]
      dsimp [IntegrableOn, μU]
      rw [Measure.restrict_restrict measurableSet_Iio, Set.Iio_inter_Ioi]
      exact hint_Ioo
    rw [hF_eq]
    have hval : (∫ u, (Set.Iio y).indicator (fun u => y * g₁ u) u ∂μU) =
        y * ∫ u in a..y, g u := by
      rw [integral_indicator measurableSet_Iio]
      dsimp [μU]
      rw [Measure.restrict_restrict measurableSet_Iio, Set.Iio_inter_Ioi,
        ← integral_Ioc_eq_integral_Ioo]
      have hcongr : EqOn (fun u => y * g₁ u) (fun u => y * g u) (Set.Ioc a y) := by
        intro u hu
        dsimp [g₁]
        rw [max_eq_left hu.1.le]
      rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
        ← intervalIntegral.integral_of_le hay, intervalIntegral.integral_const_mul]
    have hnorm : (∫ u, ‖(Set.Iio y).indicator (fun u => y * g₁ u) u‖ ∂μU) =
        ∫ u, (Set.Iio y).indicator (fun u => y * g₁ u) u ∂μU := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      dsimp only
      rw [Real.norm_eq_abs, abs_of_nonneg]
      by_cases huy : u < y
      · have hm : u ∈ Set.Iio y := huy
        rw [Set.indicator_of_mem hm]
        exact mul_nonneg hy0 (hg₁_nn u)
      · have hm : u ∉ Set.Iio y := huy
        rw [Set.indicator_of_notMem hm]
    exact ⟨hint_ind, hnorm.trans hval, hval⟩
  have hF_int : Integrable F (μY.prod μU) := by
    rw [integrable_prod_iff hF_meas]
    have hae : ∀ᵐ y ∂μY, a ≤ y := by
      rw [ae_restrict_iff' measurableSet_Ici]
      exact Filter.Eventually.of_forall fun _ hy => hy
    refine ⟨hae.mono fun y hay => (hslice_Y y hay).1, ?_⟩
    refine hint_Q.congr_fun_ae ?_
    exact hae.mono fun y hay => ((hslice_Y y hay).2.1).symm
  -- Inner `y`-slice for `u > a`: identifies `∫_{y > u} y dQ` with `zeroBiasDensity P (-u)`.
  have hslice_U : ∀ u : ℝ, a < u →
      (∫ y, F (y, u) ∂μY) = zeroBiasDensity P (-u) * g u := by
    intro u hau
    have hF_eq : (fun y => F (y, u)) = (Set.Ioi u).indicator (fun y => y * g u) := by
      funext y
      dsimp [F, S, g₁]
      by_cases huy : u < y
      · have hm1 : (y, u) ∈ {z : ℝ × ℝ | z.2 < z.1} := huy
        have hm2 : y ∈ Set.Ioi u := huy
        rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2, max_eq_left hau.le]
      · have hm1 : (y, u) ∉ {z : ℝ × ℝ | z.2 < z.1} := huy
        have hm2 : y ∉ Set.Ioi u := huy
        rw [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2]
    rw [hF_eq, integral_indicator measurableSet_Ioi]
    dsimp [μY]
    have hinter : Set.Ioi u ∩ Set.Ici a = Set.Ioi u :=
      Set.inter_eq_left.mpr fun y hy => hau.le.trans (Set.mem_Ioi.mp hy).le
    rw [Measure.restrict_restrict measurableSet_Ioi, hinter, integral_mul_const]
    have htau : (∫ y in Set.Ioi u, y ∂(Q : Measure ℝ)) = zeroBiasDensity P (-u) := by
      rw [show (Q : Measure ℝ) = Measure.map (fun x : ℝ => -x) (P : Measure ℝ) from reflectedLaw_coe P,
        emb_neg.setIntegral_map (fun y => y) (Set.Ioi u)]
      have hpre : (fun x : ℝ => -x) ⁻¹' Set.Ioi u = Set.Iio (-u) := by
        ext x; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio, lt_neg]
      rw [hpre, ← hP.zeroBiasDensity_eq_neg_Iio (-u)]
    rw [htau]
  have hae_U : ∀ᵐ u ∂μU, a < u := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact Filter.Eventually.of_forall fun _ hu => hu
  have hint_U : IntegrableOn (fun u : ℝ => zeroBiasDensity P (-u) * g u) (Set.Ioi a) volume := by
    refine hF_int.integral_prod_right.congr ?_
    exact hae_U.mono fun u hau => hslice_U u hau
  -- Transfer `IntegrableOn` and the integral from `u ∈ Ioi a` to `t = -u ∈ Iio (-a)`:
  have hint_Iio : IntegrableOn (fun t : ℝ => zeroBiasDensity P t * g (-t))
      (Set.Iio (-a)) volume := by
    have hint_map : IntegrableOn (fun t : ℝ => zeroBiasDensity P t * g (-t))
        (Set.Iio (-a)) (Measure.map (fun u : ℝ => -u) volume) := by
      rw [emb_neg.integrableOn_map_iff]
      have hpre : (fun u : ℝ => -u) ⁻¹' Set.Iio (-a) = Set.Ioi a := by
        ext u; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi, neg_lt_neg_iff]
      rw [hpre]
      exact hint_U.congr_fun (fun u _ => by simp) measurableSet_Ioi
    rwa [Measure.map_neg_eq_self (volume : Measure ℝ)] at hint_map
  refine ⟨hint_Iio, ?_⟩
  have hswap := (integral_integral_swap (μ := μY) (ν := μU) (f := fun y u => F (y, u)) hF_int).symm
  have hlhs : (∫ u, (∫ y, F (y, u) ∂μY) ∂μU) =
      ∫ t in Set.Iio (-a), zeroBiasDensity P t * g (-t) := by
    rw [integral_congr_ae (hae_U.mono fun u hau => hslice_U u hau)]
    have hcomp := integral_comp_neg_Ioi a (fun t : ℝ => zeroBiasDensity P t * g (-t))
    simp only [neg_neg] at hcomp
    rw [hcomp, integral_Iic_eq_integral_Iio]
  have hae_Y : ∀ᵐ y ∂μY, a ≤ y := by
    rw [ae_restrict_iff' measurableSet_Ici]
    exact Filter.Eventually.of_forall fun _ hy => hy
  have hrhs : (∫ y, (∫ u, F (y, u) ∂μU) ∂μY) =
      ∫ x in Set.Iic (-a), ((-x) * ∫ u in a..(-x), g u) ∂(P : Measure ℝ) := by
    rw [integral_congr_ae (hae_Y.mono fun y hay => (hslice_Y y hay).2.2)]
    dsimp [μY]
    rw [show (Q : Measure ℝ) = Measure.map (fun x : ℝ => -x) (P : Measure ℝ) from reflectedLaw_coe P,
      emb_neg.setIntegral_map (fun y => y * ∫ u in a..y, g u) (Set.Ici a), hpre_Ici]
  rw [hlhs, hrhs] at hswap
  exact hswap

/-- Helper combining `IntegrableOn` and integrals on `Set.Iio 0` and `Set.Ioi 0` into `ℝ`. -/
private theorem integrable_and_integral_of_Iio_Ioi {h : ℝ → ℝ}
    (hn : IntegrableOn h (Set.Iio 0) volume) (hp : IntegrableOn h (Set.Ioi 0) volume) :
    Integrable h volume ∧
      (∫ t : ℝ, h t) = (∫ t in Set.Iio (0 : ℝ), h t) + ∫ t in Set.Ioi (0 : ℝ), h t := by
  have hn_ic : IntegrableOn h (Set.Iic 0) volume :=
    (integrableOn_Iic_iff_integrableOn_Iio' (by simp)).mpr hn
  have hunion : IntegrableOn h (Set.Iic (0 : ℝ) ∪ Set.Ioi 0) volume := hn_ic.union hp
  rw [Set.Iic_union_Ioi] at hunion
  have hint : Integrable h volume := integrableOn_univ.mp hunion
  refine ⟨hint, ?_⟩
  rw [← setIntegral_univ (f := h), ← Set.Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hn_ic hp,
    integral_Iic_eq_integral_Iio]

/-- **`∫ τ(t) dt = 1` (`sections/core.tex`, line 179):**
for every standardized law `P`, `zeroBiasDensity P` is Lebesgue-integrable on `ℝ` with
total integral `1` (and half-line integrals `posSecondMoment P` and `negSecondMoment P`). -/
theorem StandardizedLaw.integral_zeroBiasDensity {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    Integrable (zeroBiasDensity P) volume ∧
      (∫ t in Set.Ioi (0 : ℝ), zeroBiasDensity P t) = posSecondMoment P ∧
      (∫ t in Set.Iio (0 : ℝ), zeroBiasDensity P t) = negSecondMoment P ∧
      (∫ t : ℝ, zeroBiasDensity P t) = 1 := by
  have hi_pos : IntegrableOn (fun x : ℝ => x * ∫ _t in (0 : ℝ)..x, (1 : ℝ))
      (Set.Ici 0) (P : Measure ℝ) := by
    have heq : (fun x : ℝ => x * ∫ _t in (0 : ℝ)..x, (1 : ℝ)) = fun x : ℝ => x ^ 2 := by
      funext x; rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [heq]; exact hP.integrable_sq.integrableOn
  obtain ⟨hp_int, hp_eq⟩ := hP.pos_tail_tonelli le_rfl continuousOn_const
    (fun _ _ => zero_le_one) hi_pos
  have hp_int' : IntegrableOn (zeroBiasDensity P) (Set.Ioi 0) volume := by
    simpa only [mul_one] using hp_int
  have hp_val : (∫ t in Set.Ioi (0 : ℝ), zeroBiasDensity P t) = posSecondMoment P := by
    have h1 : (∫ x in Set.Ici (0 : ℝ), (x * ∫ _t in (0 : ℝ)..x, (1 : ℝ)) ∂(P : Measure ℝ)) =
        posSecondMoment P := by
      have heq : (fun x : ℝ => x * ∫ _t in (0 : ℝ)..x, (1 : ℝ)) = fun x : ℝ => x ^ 2 := by
        funext x; rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [heq, setIntegral_Ici_zero_eq_Ioi_of_zero (by norm_num)]
      rfl
    simpa only [mul_one, h1] using hp_eq
  have hi_neg : IntegrableOn (fun x : ℝ => (-x) * ∫ _u in (0 : ℝ)..(-x), (1 : ℝ))
      (Set.Iic (-0)) (P : Measure ℝ) := by
    have heq : (fun x : ℝ => (-x) * ∫ _u in (0 : ℝ)..(-x), (1 : ℝ)) = fun x : ℝ => x ^ 2 := by
      funext x; rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [neg_zero, heq]; exact hP.integrable_sq.integrableOn
  obtain ⟨hn_int, hn_eq⟩ := hP.neg_tail_tonelli le_rfl continuousOn_const
    (fun _ _ => zero_le_one) hi_neg
  have hn_int' : IntegrableOn (zeroBiasDensity P) (Set.Iio 0) volume := by
    simpa only [neg_zero, mul_one] using hn_int
  have hn_val : (∫ t in Set.Iio (0 : ℝ), zeroBiasDensity P t) = negSecondMoment P := by
    have h1 : (∫ x in Set.Iic (0 : ℝ), ((-x) * ∫ _u in (0 : ℝ)..(-x), (1 : ℝ)) ∂(P : Measure ℝ)) =
        negSecondMoment P := by
      have heq : (fun x : ℝ => (-x) * ∫ _u in (0 : ℝ)..(-x), (1 : ℝ)) = fun x : ℝ => x ^ 2 := by
        funext x; rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [heq, setIntegral_Iic_zero_eq_Iio_of_zero (by norm_num)]
      rfl
    simpa only [neg_zero, mul_one, h1] using hn_eq
  obtain ⟨hfull_int, hfull_eq⟩ := integrable_and_integral_of_Iio_Ioi hn_int' hp_int'
  refine ⟨hfull_int, hp_val, hn_val, ?_⟩
  rw [hfull_eq, hn_val, hp_val, add_comm, posSecondMoment_add_negSecondMoment hP]

/-- **`2 ∫ |t| τ(t) dt = ρ` and `2 ∫ t τ(t) dt = γ` (`sections/core.tex`, line 179):**
exact first-moment identities of the zero-bias density. -/
theorem StandardizedLaw.integral_abs_and_id_mul_zeroBiasDensity {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    Integrable (fun t : ℝ => |t| * zeroBiasDensity P t) volume ∧
      Integrable (fun t : ℝ => t * zeroBiasDensity P t) volume ∧
      2 * (∫ t : ℝ, |t| * zeroBiasDensity P t) = thirdAbsoluteMoment P ∧
      2 * (∫ t : ℝ, t * zeroBiasDensity P t) = thirdSignedMoment P := by
  have hint_id : ∀ y : ℝ, (∫ u in (0 : ℝ)..y, u) = y ^ 2 / 2 := by
    intro y
    have hd (x : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
      convert ((hasDerivAt_id' x).pow 2).div_const 2 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (continuous_id.intervalIntegrable 0 y)]
    ring
  have hi_pos : IntegrableOn (fun x : ℝ => x * ∫ t in (0 : ℝ)..x, t)
      (Set.Ici 0) (P : Measure ℝ) := by
    have heq : (fun x : ℝ => x * ∫ t in (0 : ℝ)..x, t) = fun x : ℝ => (1 / 2) * x ^ 3 := by
      funext x; rw [hint_id]; ring
    rw [heq]; exact (hP.integrable_cube.const_mul (1 / 2)).integrableOn
  obtain ⟨hp_int, hp_eq⟩ := hP.pos_tail_tonelli le_rfl (g := fun t => t)
    continuous_id'.continuousOn (fun _ ht => ht) hi_pos
  have hp_val : (∫ t in Set.Ioi (0 : ℝ), zeroBiasDensity P t * t) = posThirdMoment P / 2 := by
    rw [hp_eq]
    have hcongr : EqOn (fun x : ℝ => x * ∫ t in (0 : ℝ)..x, t)
        (fun x : ℝ => (1 / 2) * |x| ^ 3) (Set.Ici 0) := by
      intro x hx; dsimp only; rw [hint_id, abs_of_nonneg hx]; ring
    rw [setIntegral_congr_fun measurableSet_Ici hcongr,
      setIntegral_Ici_zero_eq_Ioi_of_zero (by norm_num), integral_const_mul]
    unfold posThirdMoment; ring
  have hi_neg : IntegrableOn (fun x : ℝ => (-x) * ∫ u in (0 : ℝ)..(-x), u)
      (Set.Iic (-0)) (P : Measure ℝ) := by
    have heq : (fun x : ℝ => (-x) * ∫ u in (0 : ℝ)..(-x), u) =
        fun x : ℝ => -(1 / 2) * x ^ 3 := by
      funext x; rw [hint_id]; ring
    rw [neg_zero, heq]; exact (hP.integrable_cube.const_mul (-(1 / 2))).integrableOn
  obtain ⟨hn_int, hn_eq⟩ := hP.neg_tail_tonelli le_rfl (g := fun u => u)
    continuous_id'.continuousOn (fun _ hu => hu) hi_neg
  rw [neg_zero] at hn_int hn_eq
  have hn_val : (∫ t in Set.Iio (0 : ℝ), zeroBiasDensity P t * (-t)) =
      negThirdMoment P / 2 := by
    rw [hn_eq]
    have hcongr : EqOn (fun x : ℝ => (-x) * ∫ u in (0 : ℝ)..(-x), u)
        (fun x : ℝ => (1 / 2) * |x| ^ 3) (Set.Iic 0) := by
      intro x hx; dsimp only; rw [hint_id, abs_of_nonpos hx]; ring
    rw [setIntegral_congr_fun measurableSet_Iic hcongr,
      setIntegral_Iic_zero_eq_Iio_of_zero (by norm_num), integral_const_mul]
    unfold negThirdMoment; ring
  -- Convert to `|t| * τ(t)` and `t * τ(t)`:
  have hp_abs : IntegrableOn (fun t : ℝ => |t| * zeroBiasDensity P t) (Set.Ioi 0) volume :=
    hp_int.congr_fun (fun t ht => by dsimp; rw [abs_of_pos ht, mul_comm]) measurableSet_Ioi
  have hn_abs : IntegrableOn (fun t : ℝ => |t| * zeroBiasDensity P t) (Set.Iio 0) volume :=
    hn_int.congr_fun (fun t ht => by dsimp; rw [abs_of_neg ht, mul_comm]) measurableSet_Iio
  obtain ⟨hab_int, hab_eq⟩ := integrable_and_integral_of_Iio_Ioi hn_abs hp_abs
  have hp_id : IntegrableOn (fun t : ℝ => t * zeroBiasDensity P t) (Set.Ioi 0) volume :=
    hp_int.congr_fun (fun t _ => mul_comm _ _) measurableSet_Ioi
  have hn_id : IntegrableOn (fun t : ℝ => t * zeroBiasDensity P t) (Set.Iio 0) volume :=
    (hn_int.neg).congr_fun (fun t _ => by dsimp; ring) measurableSet_Iio
  obtain ⟨hid_int, hid_eq⟩ := integrable_and_integral_of_Iio_Ioi hn_id hp_id
  have hab_p : (∫ t in Set.Ioi (0 : ℝ), |t| * zeroBiasDensity P t) = posThirdMoment P / 2 := by
    rw [← hp_val]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht => by rw [abs_of_pos ht, mul_comm]
  have hab_n : (∫ t in Set.Iio (0 : ℝ), |t| * zeroBiasDensity P t) = negThirdMoment P / 2 := by
    rw [← hn_val]
    exact setIntegral_congr_fun measurableSet_Iio fun t ht => by rw [abs_of_neg ht, mul_comm]
  have hid_p : (∫ t in Set.Ioi (0 : ℝ), t * zeroBiasDensity P t) = posThirdMoment P / 2 := by
    rw [← hp_val]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ => mul_comm _ _
  have hid_n : (∫ t in Set.Iio (0 : ℝ), t * zeroBiasDensity P t) = -(negThirdMoment P / 2) := by
    rw [← hn_val, ← integral_neg]
    exact setIntegral_congr_fun measurableSet_Iio fun t _ => by ring
  refine ⟨hab_int, hid_int, ?_, ?_⟩
  · rw [hab_eq, hab_n, hab_p]; linarith [posThirdMoment_add_negThirdMoment hP]
  · rw [hid_eq, hid_n, hid_p]; linarith [posThirdMoment_sub_negThirdMoment hP]

/-- **`3 ∫ t^2 τ(t) dt = μ_4` (`j:local:mom:gap-signs`, `sections/acquisition.tex`, line 398):**
under finite fourth moment, `t^2 * zeroBiasDensity P t` is Lebesgue-integrable on `ℝ` and
`3 * ∫ t^2 τ(t) dt = fourthMoment P`. -/
theorem StandardizedLaw.integral_sq_mul_zeroBiasDensity {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ)) :
    Integrable (fun t : ℝ => zeroBiasDensity P t * t ^ 2) volume ∧
      3 * (∫ t : ℝ, zeroBiasDensity P t * t ^ 2) = fourthMoment P := by
  have hi_pos : IntegrableOn (fun x : ℝ => x * ∫ t in (0 : ℝ)..x, t ^ 2)
      (Set.Ici 0) (P : Measure ℝ) := by
    have heq : (fun x : ℝ => x * ∫ t in (0 : ℝ)..x, t ^ 2) = fun x : ℝ => (1 / 3) * x ^ 4 := by
      funext x; rw [integral_sq_interval]; ring
    rw [heq]; exact (h4.const_mul (1 / 3)).integrableOn
  obtain ⟨hp_int, hp_eq⟩ := hP.pos_tail_tonelli le_rfl
    (continuous_pow 2).continuousOn (fun _ _ => sq_nonneg _) hi_pos
  have hp_val : (∫ t in Set.Ioi (0 : ℝ), zeroBiasDensity P t * t ^ 2) =
      posFourthMoment P / 3 := by
    rw [hp_eq]
    have heq : (fun x : ℝ => x * ∫ t in (0 : ℝ)..x, t ^ 2) = fun x : ℝ => (1 / 3) * x ^ 4 := by
      funext x; rw [integral_sq_interval]; ring
    rw [heq, setIntegral_Ici_zero_eq_Ioi_of_zero (by norm_num), integral_const_mul]
    unfold posFourthMoment; ring
  have hi_neg : IntegrableOn (fun x : ℝ => (-x) * ∫ u in (0 : ℝ)..(-x), u ^ 2)
      (Set.Iic (-0)) (P : Measure ℝ) := by
    have heq : (fun x : ℝ => (-x) * ∫ u in (0 : ℝ)..(-x), u ^ 2) =
        fun x : ℝ => (1 / 3) * x ^ 4 := by
      funext x; rw [integral_sq_interval]; ring
    rw [neg_zero, heq]; exact (h4.const_mul (1 / 3)).integrableOn
  obtain ⟨hn_int, hn_eq⟩ := hP.neg_tail_tonelli le_rfl
    (continuous_pow 2).continuousOn (fun _ _ => sq_nonneg _) hi_neg
  rw [neg_zero] at hn_int hn_eq
  have hn_int' : IntegrableOn (fun t : ℝ => zeroBiasDensity P t * t ^ 2)
      (Set.Iio 0) volume :=
    hn_int.congr_fun (fun t _ => by dsimp; ring) measurableSet_Iio
  have hn_val : (∫ t in Set.Iio (0 : ℝ), zeroBiasDensity P t * t ^ 2) =
      negFourthMoment P / 3 := by
    have hc : (∫ t in Set.Iio (0 : ℝ), zeroBiasDensity P t * t ^ 2) =
        ∫ t in Set.Iio (0 : ℝ), zeroBiasDensity P t * (-t) ^ 2 :=
      setIntegral_congr_fun measurableSet_Iio fun t _ => by ring
    rw [hc, hn_eq]
    have heq : (fun x : ℝ => (-x) * ∫ u in (0 : ℝ)..(-x), u ^ 2) =
        fun x : ℝ => (1 / 3) * x ^ 4 := by
      funext x; rw [integral_sq_interval]; ring
    rw [heq, setIntegral_Iic_zero_eq_Iio_of_zero (by norm_num), integral_const_mul]
    unfold negFourthMoment; ring
  obtain ⟨hfull_int, hfull_eq⟩ := integrable_and_integral_of_Iio_Ioi hn_int' hp_int
  refine ⟨hfull_int, ?_⟩
  rw [hfull_eq, hn_val, hp_val]
  linarith [posFourthMoment_add_negFourthMoment h4]

/-- **`4 ∫ |t|^3 τ(t) dt = η_5` (`j:local:mom:gap-signs`, `sections/acquisition.tex`, line 398):**
under finite fifth absolute moment, `zeroBiasDensity P t * |t|^3` is Lebesgue-integrable on `ℝ`
and `4 * ∫ τ(t) |t|^3 dt = fifthAbsoluteMoment P`. -/
theorem StandardizedLaw.integral_abs_cube_mul_zeroBiasDensity {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (h5 : Integrable (fun x : ℝ => |x| ^ 5) (P : Measure ℝ)) :
    Integrable (fun t : ℝ => zeroBiasDensity P t * |t| ^ 3) volume ∧
      4 * (∫ t : ℝ, zeroBiasDensity P t * |t| ^ 3) = fifthAbsoluteMoment P := by
  have hi_pos : IntegrableOn (fun x : ℝ => x * ∫ t in (0 : ℝ)..x, t ^ 3)
      (Set.Ici 0) (P : Measure ℝ) := by
    refine ((h5.const_mul (1 / 4)).integrableOn).congr_fun ?_ measurableSet_Ici
    intro x hx
    dsimp only
    rw [integral_cube_interval, abs_of_nonneg hx]; ring
  obtain ⟨hp_int, hp_eq⟩ := hP.pos_tail_tonelli le_rfl
    (continuous_pow 3).continuousOn (fun _ ht => pow_nonneg ht 3) hi_pos
  have hp_int' : IntegrableOn (fun t : ℝ => zeroBiasDensity P t * |t| ^ 3)
      (Set.Ioi 0) volume :=
    hp_int.congr_fun (fun t ht => by dsimp; rw [abs_of_pos ht]) measurableSet_Ioi
  have hp_val : (∫ t in Set.Ioi (0 : ℝ), zeroBiasDensity P t * |t| ^ 3) =
      posFifthMoment P / 4 := by
    have hc : (∫ t in Set.Ioi (0 : ℝ), zeroBiasDensity P t * |t| ^ 3) =
        ∫ t in Set.Ioi (0 : ℝ), zeroBiasDensity P t * t ^ 3 :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht => by rw [abs_of_pos ht]
    rw [hc, hp_eq]
    have hcongr : EqOn (fun x : ℝ => x * ∫ t in (0 : ℝ)..x, t ^ 3)
        (fun x : ℝ => (1 / 4) * |x| ^ 5) (Set.Ici 0) := by
      intro x hx; dsimp only; rw [integral_cube_interval, abs_of_nonneg hx]; ring
    rw [setIntegral_congr_fun measurableSet_Ici hcongr,
      setIntegral_Ici_zero_eq_Ioi_of_zero (by norm_num), integral_const_mul]
    unfold posFifthMoment; ring
  have hi_neg : IntegrableOn (fun x : ℝ => (-x) * ∫ u in (0 : ℝ)..(-x), u ^ 3)
      (Set.Iic (-0)) (P : Measure ℝ) := by
    rw [neg_zero]
    refine ((h5.const_mul (1 / 4)).integrableOn).congr_fun ?_ measurableSet_Iic
    intro x hx
    dsimp only
    rw [integral_cube_interval, abs_of_nonpos hx]; ring
  obtain ⟨hn_int, hn_eq⟩ := hP.neg_tail_tonelli le_rfl
    (continuous_pow 3).continuousOn (fun _ hu => pow_nonneg hu 3) hi_neg
  rw [neg_zero] at hn_int hn_eq
  have hn_int' : IntegrableOn (fun t : ℝ => zeroBiasDensity P t * |t| ^ 3)
      (Set.Iio 0) volume :=
    hn_int.congr_fun (fun t ht => by dsimp; rw [abs_of_neg ht]) measurableSet_Iio
  have hn_val : (∫ t in Set.Iio (0 : ℝ), zeroBiasDensity P t * |t| ^ 3) =
      negFifthMoment P / 4 := by
    have hc : (∫ t in Set.Iio (0 : ℝ), zeroBiasDensity P t * |t| ^ 3) =
        ∫ t in Set.Iio (0 : ℝ), zeroBiasDensity P t * (-t) ^ 3 :=
      setIntegral_congr_fun measurableSet_Iio fun t ht => by rw [abs_of_neg ht]
    rw [hc, hn_eq]
    have hcongr : EqOn (fun x : ℝ => (-x) * ∫ u in (0 : ℝ)..(-x), u ^ 3)
        (fun x : ℝ => (1 / 4) * |x| ^ 5) (Set.Iic 0) := by
      intro x hx; dsimp only; rw [integral_cube_interval, abs_of_nonpos hx]; ring
    rw [setIntegral_congr_fun measurableSet_Iic hcongr,
      setIntegral_Iic_zero_eq_Iio_of_zero (by norm_num), integral_const_mul]
    unfold negFifthMoment; ring
  obtain ⟨hfull_int, hfull_eq⟩ := integrable_and_integral_of_Iio_Ioi hn_int' hp_int'
  refine ⟨hfull_int, ?_⟩
  rw [hfull_eq, hn_val, hp_val]
  linarith [posFifthMoment_add_negFifthMoment h5]

/-! ## Finite families of disjoint open support gaps and Lemma `mat:gap-potential` -/

/-- A finite family of pairwise disjoint open support gaps `(u i, v i)` of `P`
(`P(Set.Ioo (u i) (v i)) = 0`, endpoint atoms allowed). -/
structure FiniteGapFamily (P : ProbabilityMeasure ℝ) (ι : Type*) [Fintype ι] where
  u : ι → ℝ
  v : ι → ℝ
  le : ∀ i, u i ≤ v i
  pairwise_disjoint : Pairwise fun i j => Disjoint (Set.Ioo (u i) (v i)) (Set.Ioo (u j) (v j))
  support_gap : ∀ i, (P : Measure ℝ) (Set.Ioo (u i) (v i)) = 0

/-- Constant interior zero-bias density `τ_{u_i, v_i} = zeroBiasDensity P (v i)` on `(u i, v i]`. -/
def FiniteGapFamily.tau {P : ProbabilityMeasure ℝ} {ι : Type*} [Fintype ι]
    (G : FiniteGapFamily P ι) (i : ι) : ℝ :=
  zeroBiasDensity P (G.v i)

/-- Gap functional `J = ∑_i τ_i (v_i - u_i)^2` (`sections/core.tex`, line 184). -/
def gapJ {P : ProbabilityMeasure ℝ} {ι : Type*} [Fintype ι]
    (G : FiniteGapFamily P ι) : ℝ :=
  ∑ i : ι, G.tau i * (G.v i - G.u i) ^ 2

/-- First gap moment `J_1 = ∑_i τ_i ∫_{u_i}^{v_i} (t - u_i) t dt`
(`sections/core.tex`, line 292). -/
def gapJ1 {P : ProbabilityMeasure ℝ} {ι : Type*} [Fintype ι]
    (G : FiniteGapFamily P ι) : ℝ :=
  ∑ i : ι, G.tau i * ∫ t in G.u i..G.v i, (t - G.u i) * t

/-- Second gap moment `J_2 = ∑_i τ_i ∫_{u_i}^{v_i} (t - u_i) t |t| dt`
(`sections/core.tex`, line 293). -/
def gapJ2 {P : ProbabilityMeasure ℝ} {ι : Type*} [Fintype ι]
    (G : FiniteGapFamily P ι) : ℝ :=
  ∑ i : ι, G.tau i * ∫ t in G.u i..G.v i, (t - G.u i) * t * |t|

theorem FiniteGapFamily.tau_nonneg {P : ProbabilityMeasure ℝ} {ι : Type*} [Fintype ι]
    (hP : StandardizedLaw P) (G : FiniteGapFamily P ι) (i : ι) :
    0 ≤ G.tau i :=
  hP.zeroBiasDensity_nonneg (G.v i)

theorem gapJ_nonneg {P : ProbabilityMeasure ℝ} {ι : Type*} [Fintype ι]
    (hP : StandardizedLaw P) (G : FiniteGapFamily P ι) :
    0 ≤ gapJ G :=
  Finset.sum_nonneg fun i _ => mul_nonneg (G.tau_nonneg hP i) (sq_nonneg _)

/-- On each open gap `(u i, v i)`, `τ_i * ∫_{u_i}^{v_i} g = ∫_{Ioo (u i) (v i)} τ(t) g(t) dt`. -/
theorem FiniteGapFamily.tau_mul_intervalIntegral_eq_setIntegral_Ioo
    {P : ProbabilityMeasure ℝ} {ι : Type*} [Fintype ι]
    (G : FiniteGapFamily P ι) (i : ι) (g : ℝ → ℝ) :
    G.tau i * (∫ t in G.u i..G.v i, g t) =
      ∫ t in Set.Ioo (G.u i) (G.v i), zeroBiasDensity P t * g t := by
  rw [intervalIntegral.integral_of_le (G.le i), ← integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  dsimp [FiniteGapFamily.tau]
  rw [zeroBiasDensity_eq_on_gap (G.support_gap i) ht]

/-- **Lemma `mat:gap-potential` (general nonnegative kernel form on a measurable set `T`,
`sections/acquisition.tex`, lines 305–308):**
if `g ≥ 0` on `T`, `τ * g` is integrable on `T`, every open gap `(u i, v i)` lies in `T`,
and `F i ≤ ∫_{u_i}^{v_i} g`, then `∑_i τ_i F_i ≤ ∫_T τ(t) g(t) dt`. -/
theorem FiniteGapFamily.sum_tau_mul_le_setIntegral {P : ProbabilityMeasure ℝ}
    {ι : Type*} [Fintype ι] (hP : StandardizedLaw P) (G : FiniteGapFamily P ι)
    {T : Set ℝ} (hT : MeasurableSet T) {g : ℝ → ℝ} {F : ι → ℝ}
    (hsub : ∀ i, Set.Ioo (G.u i) (G.v i) ⊆ T)
    (hg_nn : ∀ t ∈ T, 0 ≤ g t)
    (hint : IntegrableOn (fun t : ℝ => zeroBiasDensity P t * g t) T volume)
    (hF : ∀ i, F i ≤ ∫ t in G.u i..G.v i, g t) :
    (∑ i : ι, G.tau i * F i) ≤ ∫ t in T, zeroBiasDensity P t * g t := by
  have hstep1 : (∑ i : ι, G.tau i * F i) ≤
      ∑ i : ι, G.tau i * ∫ t in G.u i..G.v i, g t :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hF i) (G.tau_nonneg hP i)
  have hstep2 : (∑ i : ι, G.tau i * ∫ t in G.u i..G.v i, g t) =
      ∫ t in ⋃ i : ι, Set.Ioo (G.u i) (G.v i), zeroBiasDensity P t * g t := by
    simp_rw [G.tau_mul_intervalIntegral_eq_setIntegral_Ioo]
    rw [← tsum_fintype (L := SummationFilter.unconditional _),
      ← integral_iUnion (fun _ => measurableSet_Ioo) G.pairwise_disjoint
        (hint.mono_set (Set.iUnion_subset hsub))]
  rw [hstep2] at hstep1
  refine hstep1.trans (setIntegral_mono_set hint ?_ ?_)
  · rw [Filter.EventuallyLE, ae_restrict_iff' hT]
    exact Filter.Eventually.of_forall fun t ht =>
      mul_nonneg (hP.zeroBiasDensity_nonneg t) (hg_nn t ht)
  · exact Filter.Eventually.of_forall fun t ht => Set.iUnion_subset hsub ht

/-- **Lemma `mat:gap-potential` (global nonnegative kernel form on `ℝ`,
`sections/acquisition.tex`, lines 306–308):**
if `g ≥ 0` on `ℝ`, `τ * g` is Lebesgue-integrable, and `F i ≤ ∫_{u_i}^{v_i} g`, then
`∑_i τ_i F_i ≤ ∫ τ(t) g(t) dt`. -/
theorem FiniteGapFamily.sum_tau_mul_le_integral {P : ProbabilityMeasure ℝ}
    {ι : Type*} [Fintype ι] (hP : StandardizedLaw P) (G : FiniteGapFamily P ι)
    {g : ℝ → ℝ} {F : ι → ℝ}
    (hg_nn : ∀ t, 0 ≤ g t)
    (hint : Integrable (fun t : ℝ => zeroBiasDensity P t * g t) volume)
    (hF : ∀ i, F i ≤ ∫ t in G.u i..G.v i, g t) :
    (∑ i : ι, G.tau i * F i) ≤ ∫ t : ℝ, zeroBiasDensity P t * g t := by
  rw [← setIntegral_univ]
  exact G.sum_tau_mul_le_setIntegral hP MeasurableSet.univ (fun _ _ _ => trivial)
    (fun t _ => hg_nn t) hint.integrableOn hF

/-- **Lemma `mat:gap-potential` (positive potential form on `[b, R]`,
`sections/acquisition.tex`, lines 298–304):**
for `0 ≤ b ≤ R`, `∀ᵐ x ∂P, 0 < x → x ≤ R`, disjoint open support gaps `(u_i, v_i) ⊆ [b, R]`,
and `K` differentiable on `[b, R]` with continuous nonnegative derivative `K' ≥ 0` on `[b, R]`,
any charges `F_i ≤ K(v_i) - K(u_i)` satisfy
`∑_i τ_i F_i ≤ ∫_{x ≥ b} x (K x - K b) dP`. -/
theorem FiniteGapFamily.sum_tau_mul_le_pos_potential {P : ProbabilityMeasure ℝ}
    {ι : Type*} [Fintype ι] (hP : StandardizedLaw P) (G : FiniteGapFamily P ι)
    {b R : ℝ} (hb : 0 ≤ b) (hbR : b ≤ R)
    (hR : ∀ᵐ x ∂(P : Measure ℝ), 0 < x → x ≤ R)
    (hG : ∀ i, b ≤ G.u i ∧ G.v i ≤ R)
    {K K' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Set.Icc b R, HasDerivAt K (K' t) t)
    (hK'_cont : ContinuousOn K' (Set.Icc b R))
    (hK'_nn : ∀ t ∈ Set.Icc b R, 0 ≤ K' t)
    {F : ι → ℝ} (hF : ∀ i, F i ≤ K (G.v i) - K (G.u i)) :
    (∑ i : ι, G.tau i * F i) ≤
      ∫ x in Set.Ici b, x * (K x - K b) ∂(P : Measure ℝ) := by
  -- Clamped continuous nonnegative extension of `K'` from `[b, R]` to all of `ℝ`:
  set clamp : ℝ → ℝ := fun t => min (max t b) R
  have hclamp_mem : ∀ t, clamp t ∈ Set.Icc b R :=
    fun t => ⟨le_min (le_max_right t b) hbR, min_le_right _ _⟩
  have hclamp_id : ∀ t ∈ Set.Icc b R, clamp t = t := by
    intro t ht; dsimp [clamp]; rw [max_eq_left ht.1, min_eq_left ht.2]
  set K₁' : ℝ → ℝ := fun t => K' (clamp t)
  have hK₁'_cont : Continuous K₁' :=
    hK'_cont.comp_continuous ((continuous_id.max continuous_const).min continuous_const) hclamp_mem
  have hK₁'_nn : ∀ t, 0 ≤ K₁' t := fun t => hK'_nn (clamp t) (hclamp_mem t)
  -- FTC on every subinterval `[u, v] ⊆ [b, R]`:
  have hftc : ∀ {u v : ℝ}, b ≤ u → u ≤ v → v ≤ R →
      (∫ t in u..v, K₁' t) = K v - K u := by
    intro u v hbu huv hvR
    have hcongr : EqOn K₁' K' (Set.uIcc u v) := by
      intro t ht
      rw [Set.uIcc_of_le huv] at ht
      exact congrArg K' (hclamp_id t ⟨hbu.trans ht.1, ht.2.trans hvR⟩)
    have hsub_uIcc : Set.uIcc u v ⊆ Set.Icc b R := by
      rw [Set.uIcc_of_le huv]
      exact fun t ht => ⟨hbu.trans ht.1, ht.2.trans hvR⟩
    have hint_uv : IntervalIntegrable K' volume u v :=
      (hK₁'_cont.intervalIntegrable u v).congr (hcongr.mono Set.uIoc_subset_uIcc)
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hderiv t (hsub_uIcc ht)) hint_uv]
  -- Continuity of `K` on `[b, R]` gives boundedness and `P`-integrability of `x * ∫_b^x K₁'`:
  have hK_cont : ContinuousOn K (Set.Icc b R) := HasDerivAt.continuousOn hderiv
  have hKc_cont : Continuous (fun x : ℝ => x * (K (clamp x) - K b)) :=
    continuous_id.mul ((hK_cont.comp_continuous
      ((continuous_id.max continuous_const).min continuous_const) hclamp_mem).sub continuous_const)
  have hae_Ici : ∀ᵐ x ∂((P : Measure ℝ).restrict (Set.Ici b)),
      x = 0 ∨ x ∈ Set.Icc b R := by
    rw [ae_restrict_iff' measurableSet_Ici]
    filter_upwards [hR] with x hx hbx
    rcases eq_or_lt_of_le (hb.trans hbx) with h0 | hpos
    · exact Or.inl h0.symm
    · exact Or.inr ⟨hbx, hx hpos⟩
  have hae_eq : (fun x : ℝ => x * ∫ t in b..x, K₁' t) =ᵐ[(P : Measure ℝ).restrict (Set.Ici b)]
      fun x : ℝ => x * (K x - K b) := by
    filter_upwards [hae_Ici] with x hx
    rcases hx with rfl | hx_mem
    · simp
    · show x * (∫ t in b..x, K₁' t) = x * (K x - K b)
      rw [hftc le_rfl hx_mem.1 hx_mem.2]
  have hae_clamp : (fun x : ℝ => x * (K (clamp x) - K b)) =ᵐ[(P : Measure ℝ).restrict (Set.Ici b)]
      fun x : ℝ => x * ∫ t in b..x, K₁' t := by
    filter_upwards [hae_Ici] with x hx
    rcases hx with rfl | hx_mem
    · simp
    · show x * (K (clamp x) - K b) = x * ∫ t in b..x, K₁' t
      rw [hclamp_id x hx_mem, hftc le_rfl hx_mem.1 hx_mem.2]
  have hKR_nn : 0 ≤ K R - K b := by
    rw [← hftc le_rfl hbR le_rfl]
    exact intervalIntegral.integral_nonneg hbR fun t _ => hK₁'_nn t
  have hint_P : IntegrableOn (fun x : ℝ => x * ∫ t in b..x, K₁' t)
      (Set.Ici b) (P : Measure ℝ) := by
    refine Integrable.congr ?_ hae_clamp
    refine (integrable_const (R * (K R - K b))).mono' hKc_cont.aestronglyMeasurable ?_
    filter_upwards [hae_Ici] with x hx
    rcases hx with rfl | hx_mem
    · simp only [zero_mul, norm_zero]
      exact mul_nonneg (hb.trans hbR) hKR_nn
    · rw [hclamp_id x hx_mem, Real.norm_eq_abs]
      have hK_step : 0 ≤ K x - K b ∧ K x - K b ≤ K R - K b := by
        rw [← hftc le_rfl hx_mem.1 hx_mem.2, ← hftc le_rfl hbR le_rfl,
          ← intervalIntegral.integral_add_adjacent_intervals
            (hK₁'_cont.intervalIntegrable b x) (hK₁'_cont.intervalIntegrable x R)]
        have h1 : 0 ≤ ∫ t in b..x, K₁' t :=
          intervalIntegral.integral_nonneg hx_mem.1 fun t _ => hK₁'_nn t
        have h2 : 0 ≤ ∫ t in x..R, K₁' t :=
          intervalIntegral.integral_nonneg hx_mem.2 fun t _ => hK₁'_nn t
        exact ⟨h1, by linarith⟩
      have hx0 : 0 ≤ x := hb.trans hx_mem.1
      rw [abs_of_nonneg (mul_nonneg hx0 hK_step.1)]
      exact mul_le_mul hx_mem.2 hK_step.2 hK_step.1 (hb.trans hbR)
  obtain ⟨hint_T, hton⟩ := hP.pos_tail_tonelli hb hK₁'_cont.continuousOn
    (fun t _ => hK₁'_nn t) hint_P
  have hsub : ∀ i, Set.Ioo (G.u i) (G.v i) ⊆ Set.Ioi b :=
    fun i _ ht => lt_of_le_of_lt (hG i).1 ht.1
  have hF' : ∀ i, F i ≤ ∫ t in G.u i..G.v i, K₁' t := by
    intro i
    rw [hftc (hG i).1 (G.le i) (hG i).2]
    exact hF i
  calc (∑ i : ι, G.tau i * F i)
      ≤ ∫ t in Set.Ioi b, zeroBiasDensity P t * K₁' t :=
        G.sum_tau_mul_le_setIntegral hP measurableSet_Ioi hsub
          (fun t _ => hK₁'_nn t) hint_T hF'
    _ = ∫ x in Set.Ici b, (x * ∫ t in b..x, K₁' t) ∂(P : Measure ℝ) := hton
    _ = ∫ x in Set.Ici b, x * (K x - K b) ∂(P : Measure ℝ) := integral_congr_ae hae_eq

/-- **Lemma `mat:gap-potential` (reflected negative potential form on `[-R, -a]`,
`sections/acquisition.tex`, line 305):**
for `0 ≤ a ≤ R`, `∀ᵐ x ∂P, x < 0 → -R ≤ x`, disjoint open support gaps `(u_i, v_i) ⊆ [-R, -a]`,
and `K` differentiable on `[a, R]` with continuous nonnegative derivative `K' ≥ 0` on `[a, R]`,
any charges `F_i ≤ K(-u_i) - K(-v_i)` satisfy
`∑_i τ_i F_i ≤ ∫_{x ≤ -a} (-x) (K (-x) - K a) dP`. -/
theorem FiniteGapFamily.sum_tau_mul_le_neg_potential {P : ProbabilityMeasure ℝ}
    {ι : Type*} [Fintype ι] (hP : StandardizedLaw P) (G : FiniteGapFamily P ι)
    {a R : ℝ} (ha : 0 ≤ a) (haR : a ≤ R)
    (hR : ∀ᵐ x ∂(P : Measure ℝ), x < 0 → -R ≤ x)
    (hG : ∀ i, -R ≤ G.u i ∧ G.v i ≤ -a)
    {K K' : ℝ → ℝ}
    (hderiv : ∀ u ∈ Set.Icc a R, HasDerivAt K (K' u) u)
    (hK'_cont : ContinuousOn K' (Set.Icc a R))
    (hK'_nn : ∀ u ∈ Set.Icc a R, 0 ≤ K' u)
    {F : ι → ℝ} (hF : ∀ i, F i ≤ K (-G.u i) - K (-G.v i)) :
    (∑ i : ι, G.tau i * F i) ≤
      ∫ x in Set.Iic (-a), (-x) * (K (-x) - K a) ∂(P : Measure ℝ) := by
  set clamp : ℝ → ℝ := fun u => min (max u a) R
  have hclamp_mem : ∀ u, clamp u ∈ Set.Icc a R :=
    fun u => ⟨le_min (le_max_right u a) haR, min_le_right _ _⟩
  have hclamp_id : ∀ u ∈ Set.Icc a R, clamp u = u := by
    intro u hu; dsimp [clamp]; rw [max_eq_left hu.1, min_eq_left hu.2]
  set K₁' : ℝ → ℝ := fun u => K' (clamp u)
  have hK₁'_cont : Continuous K₁' :=
    hK'_cont.comp_continuous ((continuous_id.max continuous_const).min continuous_const) hclamp_mem
  have hK₁'_nn : ∀ u, 0 ≤ K₁' u := fun u => hK'_nn (clamp u) (hclamp_mem u)
  have hftc : ∀ {u v : ℝ}, a ≤ u → u ≤ v → v ≤ R →
      (∫ s in u..v, K₁' s) = K v - K u := by
    intro u v hau huv hvR
    have hcongr : EqOn K₁' K' (Set.uIcc u v) := by
      intro s hs
      rw [Set.uIcc_of_le huv] at hs
      exact congrArg K' (hclamp_id s ⟨hau.trans hs.1, hs.2.trans hvR⟩)
    have hsub_uIcc : Set.uIcc u v ⊆ Set.Icc a R := by
      rw [Set.uIcc_of_le huv]
      exact fun s hs => ⟨hau.trans hs.1, hs.2.trans hvR⟩
    have hint_uv : IntervalIntegrable K' volume u v :=
      (hK₁'_cont.intervalIntegrable u v).congr (hcongr.mono Set.uIoc_subset_uIcc)
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => hderiv s (hsub_uIcc hs)) hint_uv]
  have hK_cont : ContinuousOn K (Set.Icc a R) := HasDerivAt.continuousOn hderiv
  have hKc_cont : Continuous (fun x : ℝ => (-x) * (K (clamp (-x)) - K a)) :=
    continuous_neg.mul ((hK_cont.comp_continuous
      (((continuous_neg.max continuous_const)).min continuous_const)
      fun x => hclamp_mem (-x)).sub continuous_const)
  have hae_Iic : ∀ᵐ x ∂((P : Measure ℝ).restrict (Set.Iic (-a))),
      x = 0 ∨ (-x) ∈ Set.Icc a R := by
    rw [ae_restrict_iff' measurableSet_Iic]
    filter_upwards [hR] with x hx hxa
    have hx0 : x ≤ 0 := hxa.trans (by linarith)
    rcases eq_or_lt_of_le hx0 with rfl | hneg
    · exact Or.inl rfl
    · exact Or.inr ⟨by linarith [Set.mem_Iic.mp hxa], by linarith [hx hneg]⟩
  have hae_eq : (fun x : ℝ => (-x) * ∫ u in a..(-x), K₁' u) =ᵐ[(P : Measure ℝ).restrict (Set.Iic (-a))]
      fun x : ℝ => (-x) * (K (-x) - K a) := by
    filter_upwards [hae_Iic] with x hx
    rcases hx with rfl | hx_mem
    · simp
    · show (-x) * (∫ u in a..(-x), K₁' u) = (-x) * (K (-x) - K a)
      rw [hftc le_rfl hx_mem.1 hx_mem.2]
  have hae_clamp : (fun x : ℝ => (-x) * (K (clamp (-x)) - K a)) =ᵐ[(P : Measure ℝ).restrict (Set.Iic (-a))]
      fun x : ℝ => (-x) * ∫ u in a..(-x), K₁' u := by
    filter_upwards [hae_Iic] with x hx
    rcases hx with rfl | hx_mem
    · simp
    · show (-x) * (K (clamp (-x)) - K a) = (-x) * ∫ u in a..(-x), K₁' u
      rw [hclamp_id (-x) hx_mem, hftc le_rfl hx_mem.1 hx_mem.2]
  have hKR_nn : 0 ≤ K R - K a := by
    rw [← hftc le_rfl haR le_rfl]
    exact intervalIntegral.integral_nonneg haR fun u _ => hK₁'_nn u
  have hint_P : IntegrableOn (fun x : ℝ => (-x) * ∫ u in a..(-x), K₁' u)
      (Set.Iic (-a)) (P : Measure ℝ) := by
    refine Integrable.congr ?_ hae_clamp
    refine (integrable_const (R * (K R - K a))).mono' hKc_cont.aestronglyMeasurable ?_
    filter_upwards [hae_Iic] with x hx
    rcases hx with rfl | hx_mem
    · simp only [neg_zero, zero_mul, norm_zero]
      exact mul_nonneg (ha.trans haR) hKR_nn
    · rw [hclamp_id (-x) hx_mem, Real.norm_eq_abs]
      have hK_step : 0 ≤ K (-x) - K a ∧ K (-x) - K a ≤ K R - K a := by
        rw [← hftc le_rfl hx_mem.1 hx_mem.2, ← hftc le_rfl haR le_rfl,
          ← intervalIntegral.integral_add_adjacent_intervals
            (hK₁'_cont.intervalIntegrable a (-x)) (hK₁'_cont.intervalIntegrable (-x) R)]
        have h1 : 0 ≤ ∫ u in a..(-x), K₁' u :=
          intervalIntegral.integral_nonneg hx_mem.1 fun u _ => hK₁'_nn u
        have h2 : 0 ≤ ∫ u in (-x)..R, K₁' u :=
          intervalIntegral.integral_nonneg hx_mem.2 fun u _ => hK₁'_nn u
        exact ⟨h1, by linarith⟩
      have hx0 : 0 ≤ -x := ha.trans hx_mem.1
      rw [abs_of_nonneg (mul_nonneg hx0 hK_step.1)]
      exact mul_le_mul hx_mem.2 hK_step.2 hK_step.1 (ha.trans haR)
  obtain ⟨hint_T, hton⟩ := hP.neg_tail_tonelli ha hK₁'_cont.continuousOn
    (fun u _ => hK₁'_nn u) hint_P
  have hsub : ∀ i, Set.Ioo (G.u i) (G.v i) ⊆ Set.Iio (-a) :=
    fun i _ ht => lt_of_lt_of_le ht.2 (hG i).2
  have hF' : ∀ i, F i ≤ ∫ t in G.u i..G.v i, K₁' (-t) := by
    intro i
    rw [intervalIntegral.integral_comp_neg,
      hftc (by linarith [(hG i).2]) (by linarith [G.le i]) (by linarith [(hG i).1])]
    exact hF i
  calc (∑ i : ι, G.tau i * F i)
      ≤ ∫ t in Set.Iio (-a), zeroBiasDensity P t * K₁' (-t) :=
        G.sum_tau_mul_le_setIntegral hP measurableSet_Iio hsub
          (fun t _ => hK₁'_nn (-t)) hint_T hF'
    _ = ∫ x in Set.Iic (-a), ((-x) * ∫ u in a..(-x), K₁' u) ∂(P : Measure ℝ) := hton
    _ = ∫ x in Set.Iic (-a), (-x) * (K (-x) - K a) ∂(P : Measure ℝ) := integral_congr_ae hae_eq

/-! ## Theorem `j:core:defect` gap bounds, central-gap licensing, and compact bounds -/

/-- Auxiliary one-sided gap integral bound: if `0 ≤ u ≤ v` or `u ≤ v ≤ 0`, then
`(v - u)^2 ≤ 2 * ∫_u^v |t| dt`. -/
private theorem sq_sub_le_two_mul_integral_abs_of_same_sign {u v : ℝ} (huv : u ≤ v)
    (hsign : 0 ≤ u ∨ v ≤ 0) :
    (v - u) ^ 2 ≤ ∫ t in u..v, 2 * |t| := by
  have hd_pos (x : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    convert (hasDerivAt_id' x).pow 2 using 1; ring
  have hd_neg (x : ℝ) : HasDerivAt (fun t : ℝ => -(t ^ 2)) (2 * (-x)) x := by
    convert ((hasDerivAt_id' x).pow 2).neg using 1; ring
  rcases hsign with hu | hv
  · have hcongr : EqOn (fun t : ℝ => 2 * |t|) (fun t : ℝ => 2 * t) (Set.uIcc u v) := by
      intro t ht; rw [Set.uIcc_of_le huv] at ht; dsimp; rw [abs_of_nonneg (hu.trans ht.1)]
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd_pos x)
        ((show Continuous (fun t : ℝ => 2 * t) by fun_prop).intervalIntegrable u v)]
    nlinarith
  · have hcongr : EqOn (fun t : ℝ => 2 * |t|) (fun t : ℝ => 2 * (-t)) (Set.uIcc u v) := by
      intro t ht; rw [Set.uIcc_of_le huv] at ht; dsimp; rw [abs_of_nonpos (ht.2.trans hv)]
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd_neg x)
        ((show Continuous (fun t : ℝ => 2 * (-t)) by fun_prop).intervalIntegrable u v)]
    nlinarith

/-- **Gap bound and defect floor without a zero-crossing gap
(`Theorem j:core:defect`, line 198; `j:local:moments`(b), lines 374–377):**
if no gap `(u_i, v_i)` strictly straddles `0` (`∀ i, 0 ≤ u_i ∨ v_i ≤ 0`, which holds in
particular whenever `0 ∈ supp P`), then `gapJ G ≤ ρ` and
`D = (3 + √10) ρ - γ - 3 gapJ G ≥ √10 ρ - γ ≥ (√10 - 1) ρ`.
Consequently `D < (√10 - 1) ρ` licenses a zero-crossing central gap `(-A, B)` with `A, B > 0`. -/
theorem StandardizedLaw.gapJ_le_rho_and_defect_ge_of_no_zero_crossing
    {P : ProbabilityMeasure ℝ} {ι : Type*} [Fintype ι]
    (hP : StandardizedLaw P) (G : FiniteGapFamily P ι)
    (hno_cross : ∀ i, 0 ≤ G.u i ∨ G.v i ≤ 0) :
    gapJ G ≤ thirdAbsoluteMoment P ∧
      Real.sqrt 10 * thirdAbsoluteMoment P - thirdSignedMoment P ≤
        (3 + Real.sqrt 10) * thirdAbsoluteMoment P - thirdSignedMoment P - 3 * gapJ G ∧
      (Real.sqrt 10 - 1) * thirdAbsoluteMoment P ≤
        (3 + Real.sqrt 10) * thirdAbsoluteMoment P - thirdSignedMoment P - 3 * gapJ G := by
  obtain ⟨hab_int, _, hab_val, _⟩ := hP.integral_abs_and_id_mul_zeroBiasDensity
  have hint : Integrable (fun t : ℝ => zeroBiasDensity P t * (2 * |t|)) volume :=
    (hab_int.const_mul 2).congr (Filter.Eventually.of_forall fun t => by dsimp; ring)
  have hval : (∫ t : ℝ, zeroBiasDensity P t * (2 * |t|)) = thirdAbsoluteMoment P := by
    have heq : (fun t : ℝ => zeroBiasDensity P t * (2 * |t|)) =
        fun t : ℝ => 2 * (|t| * zeroBiasDensity P t) := by funext t; ring
    rw [heq, integral_const_mul, hab_val]
  have hJ : gapJ G ≤ thirdAbsoluteMoment P := by
    unfold gapJ
    rw [← hval]
    exact G.sum_tau_mul_le_integral hP (fun t => by positivity) hint
      fun i => sq_sub_le_two_mul_integral_abs_of_same_sign (G.le i) (hno_cross i)
  have hγ : thirdSignedMoment P ≤ thirdAbsoluteMoment P :=
    (abs_le.mp (abs_thirdSignedMoment_le_thirdAbsoluteMoment P)).2
  exact ⟨hJ, by linarith, by linarith⟩

/-- **Unconditional `gapJ G ≤ ρ + 2 m ≤ ρ + 1` and `D ≥ 0`
(`Theorem j:core:defect`, `sections/core.tex`, lines 192–194 & 211;
`sections/acquisition.tex`, line 416):**
for every standardized law `P` and every finite family `G` of disjoint open support gaps,
`gapJ G ≤ thirdAbsoluteMoment P + 2 * halfAbsMean P ≤ thirdAbsoluteMoment P + 1`,
`1 / (2 * thirdAbsoluteMoment P) ≤ halfAbsMean P ≤ 1 / 2`, and
`D = (3 + √10) * thirdAbsoluteMoment P - thirdSignedMoment P - 3 * gapJ G ≥ 0`. -/
theorem StandardizedLaw.gapJ_le_and_defect_nonneg
    {P : ProbabilityMeasure ℝ} {ι : Type*} [Fintype ι]
    (hP : StandardizedLaw P) (G : FiniteGapFamily P ι) :
    gapJ G ≤ thirdAbsoluteMoment P + 2 * halfAbsMean P ∧
      gapJ G ≤ thirdAbsoluteMoment P + 1 ∧
      (1 / (2 * thirdAbsoluteMoment P) ≤ halfAbsMean P ∧ halfAbsMean P ≤ 1 / 2) ∧
      0 ≤ (3 + Real.sqrt 10) * thirdAbsoluteMoment P - thirdSignedMoment P - 3 * gapJ G := by
  have hm_upper : halfAbsMean P ≤ 1 / 2 := by linarith [hP.two_mul_halfAbsMean_le_one]
  have hm_lower : 1 / (2 * thirdAbsoluteMoment P) ≤ halfAbsMean P := by
    have hmax := (le_max_left _ _).trans hP.halfAbsMean_ge_max
    have hnum : (1 : ℝ) / (2 * thirdAbsoluteMoment P) ≤
        (1 + signedSecondMoment P ^ 2) / (2 * thirdAbsoluteMoment P) := by
      refine div_le_div_of_nonneg_right ?_ (mul_pos (by norm_num) hP.thirdAbsoluteMoment_pos).le
      nlinarith [sq_nonneg (signedSecondMoment P)]
    exact hnum.trans hmax
  obtain ⟨hab_int, _, hab_val, _⟩ := hP.integral_abs_and_id_mul_zeroBiasDensity
  have hint : Integrable (fun t : ℝ => zeroBiasDensity P t * (2 * |t|)) volume :=
    (hab_int.const_mul 2).congr (Filter.Eventually.of_forall fun t => by dsimp; ring)
  have hval : (∫ t : ℝ, zeroBiasDensity P t * (2 * |t|)) = thirdAbsoluteMoment P := by
    have heq : (fun t : ℝ => zeroBiasDensity P t * (2 * |t|)) =
        fun t : ℝ => 2 * (|t| * zeroBiasDensity P t) := by funext t; ring
    rw [heq, integral_const_mul, hab_val]
  -- Check whether any index `i₀` strictly straddles `0`:
  have hJ : gapJ G ≤ thirdAbsoluteMoment P + 2 * halfAbsMean P := by
    by_cases hcross : ∃ i₀ : ι, G.u i₀ < 0 ∧ 0 < G.v i₀
    · obtain ⟨i₀, hu₀, hv₀⟩ := hcross
      -- By pairwise disjointness of `Ioo (u i) (v i)`, `i₀` is the unique gap containing `0`.
      have huniq : ∀ i : ι, i ≠ i₀ → 0 ≤ G.u i ∨ G.v i ≤ 0 := by
        intro i hne
        by_contra hboth
        have h1 : G.u i < 0 := not_le.mp fun h => hboth (Or.inl h)
        have h2 : 0 < G.v i := not_le.mp fun h => hboth (Or.inr h)
        have h0_i : (0 : ℝ) ∈ Set.Ioo (G.u i) (G.v i) := ⟨h1, h2⟩
        have h0_i₀ : (0 : ℝ) ∈ Set.Ioo (G.u i₀) (G.v i₀) := ⟨hu₀, hv₀⟩
        exact Set.disjoint_left.mp (G.pairwise_disjoint hne) h0_i h0_i₀
      set A := -G.u i₀
      set B := G.v i₀
      have hA_pos : 0 < A := by dsimp [A]; linarith
      have hB_pos : 0 < B := hv₀
      have hgap0 : (P : Measure ℝ) (Set.Ioo (-A) B) = 0 := by
        simpa [A, B] using G.support_gap i₀
      have htau_i₀ : G.tau i₀ = halfAbsMean P :=
        (zeroBiasDensity_eq_halfAbsMean_on_central_gap hA_pos.le hB_pos.le hgap0).1
      have hAB_le : A * B ≤ 1 :=
        (hP.central_gap_moment_bounds hA_pos.le hB_pos.le
          (measure_Ioo_eq_zero_iff_ae_le_or_ge.mp hgap0)).2.2.2.2.2.2.2.2
      -- On `(-A, B)`, `∫_{-A}^B 2 |t| dt = A^2 + B^2`, so `(B - (-A))^2 ≤ ∫_{-A}^B 2 |t| dt + 2`.
      have hint_i₀ : (G.v i₀ - G.u i₀) ^ 2 ≤ (∫ t in G.u i₀..G.v i₀, 2 * |t|) + 2 := by
        have hi_2abs : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ => 2 * |t|) volume a b :=
          fun a b => (show Continuous (fun t : ℝ => 2 * |t|) by fun_prop).intervalIntegrable a b
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hi_2abs (G.u i₀) 0) (hi_2abs 0 (G.v i₀))]
        have hd_pos (x : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
          convert (hasDerivAt_id' x).pow 2 using 1; ring
        have hd_neg (x : ℝ) : HasDerivAt (fun t : ℝ => -(t ^ 2)) (2 * (-x)) x := by
          convert ((hasDerivAt_id' x).pow 2).neg using 1; ring
        have hc_neg : EqOn (fun t : ℝ => 2 * |t|) (fun t : ℝ => 2 * (-t))
            (Set.uIcc (G.u i₀) 0) := by
          intro t ht; rw [Set.uIcc_of_le hu₀.le] at ht; dsimp; rw [abs_of_nonpos ht.2]
        have hc_pos : EqOn (fun t : ℝ => 2 * |t|) (fun t : ℝ => 2 * t)
            (Set.uIcc 0 (G.v i₀)) := by
          intro t ht; rw [Set.uIcc_of_le hv₀.le] at ht; dsimp; rw [abs_of_nonneg ht.1]
        rw [intervalIntegral.integral_congr hc_neg,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd_neg x)
            ((show Continuous (fun t : ℝ => 2 * (-t)) by fun_prop).intervalIntegrable (G.u i₀) 0),
          intervalIntegral.integral_congr hc_pos,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd_pos x)
            ((show Continuous (fun t : ℝ => 2 * t) by fun_prop).intervalIntegrable 0 (G.v i₀))]
        dsimp [A, B] at hAB_le
        nlinarith
      classical
      set F : ι → ℝ := fun i => if i = i₀ then (G.v i - G.u i) ^ 2 - 2 else (G.v i - G.u i) ^ 2
      have hF_le : ∀ i, F i ≤ ∫ t in G.u i..G.v i, 2 * |t| := by
        intro i
        dsimp [F]
        split_ifs with h
        · subst h; linarith [hint_i₀]
        · exact sq_sub_le_two_mul_integral_abs_of_same_sign (G.le i) (huniq i h)
      have hsum_F := G.sum_tau_mul_le_integral hP (fun t => by positivity) hint hF_le
      rw [hval] at hsum_F
      have hdiff : gapJ G - ∑ i : ι, G.tau i * F i = 2 * G.tau i₀ := by
        unfold gapJ
        rw [← Finset.sum_sub_distrib]
        have heq : ∀ i ∈ (Finset.univ : Finset ι),
            G.tau i * (G.v i - G.u i) ^ 2 - G.tau i * F i =
              if i = i₀ then 2 * G.tau i₀ else 0 := by
          intro i _
          dsimp [F]
          split_ifs with h
          · subst h; ring
          · ring
        rw [Finset.sum_congr rfl heq, Finset.sum_ite_eq' Finset.univ i₀]
        simp
      rw [htau_i₀] at hdiff
      linarith
    · have hno : ∀ i : ι, 0 ≤ G.u i ∨ G.v i ≤ 0 := by
        intro i
        by_contra hboth
        have h1 : G.u i < 0 := not_le.mp fun h => hboth (Or.inl h)
        have h2 : 0 < G.v i := not_le.mp fun h => hboth (Or.inr h)
        exact hcross ⟨i, h1, h2⟩
      have h1 := (hP.gapJ_le_rho_and_defect_ge_of_no_zero_crossing G hno).1
      linarith [hP.halfAbsMean_pos]
  have hcircle := hP.gamma_add_six_halfAbsMean_le_sqrt10_rho
  refine ⟨hJ, by linarith, ⟨hm_lower, hm_upper⟩, ?_⟩
  have hid : (3 + Real.sqrt 10) * thirdAbsoluteMoment P - thirdSignedMoment P - 3 * gapJ G =
      (Real.sqrt 10 * thirdAbsoluteMoment P - thirdSignedMoment P - 6 * halfAbsMean P) +
        3 * (thirdAbsoluteMoment P + 2 * halfAbsMean P - gapJ G) := by ring
  rw [hid]
  linarith

/-- **`Theorem j:core:defect` (`D < 2` corollary, `sections/core.tex`, lines 211–212):**
when `(-A, B)` (`0 < A`, `0 < B`) is a central support gap, `J_o ≤ (T_+ - 2 B R_+) + (T_- - 2 A R_-)`,
and `D ≤ 2`, one has `T_+ + T_- ≤ D / 2` and `Real.sqrt (2 - D) ≤ A + B`. -/
theorem StandardizedLaw.central_gap_sum_ge_sqrt_two_sub_defect
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {A B J_o : ℝ}
    (hA : 0 < A) (hB : 0 < B)
    (hgap : ∀ᵐ x ∂(P : Measure ℝ), x ≤ -A ∨ B ≤ x)
    (hJo : J_o ≤ (centralTPos P B - 2 * B * centralRPos P B) +
      (centralTNeg P A - 2 * A * centralRNeg P A)) :
    let σ := Real.sqrt 10
    let m := halfAbsMean P
    let D := (3 + σ) * thirdAbsoluteMoment P - thirdSignedMoment P -
      3 * (m * (A + B) ^ 2 + J_o)
    0 ≤ D ∧
      centralTPos P B + centralTNeg P A ≤ D / 2 ∧
      (D ≤ 2 → Real.sqrt (2 - D) ≤ A + B) := by
  obtain ⟨hRp, hRn, hTp, hTn, _, _, _, _, _⟩ := hP.central_gap_moment_bounds hA.le hB.le hgap
  have hdec := hP.central_gap_defect_decomposition A B J_o
  dsimp only at hdec ⊢
  set σ := Real.sqrt 10
  set m := halfAbsMean P
  set D := (3 + σ) * thirdAbsoluteMoment P - thirdSignedMoment P -
    3 * (m * (A + B) ^ 2 + J_o)
  have hsqrt9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hσ_gt : 3 < σ := by
    rw [← hsqrt9]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hm_pos : 0 < m := hP.halfAbsMean_pos
  have hm_le : m ≤ 1 / 2 := by linarith [hP.two_mul_halfAbsMean_le_one]
  have houter : 0 ≤ centralTPos P B + centralTNeg P A - J_o := by
    have h1 : 0 ≤ 2 * B * centralRPos P B := by positivity
    have h2 : 0 ≤ 2 * A * centralRNeg P A := by positivity
    linarith
  have hsq_nn : 0 ≤ m * (Real.sqrt (σ + 1) * A - Real.sqrt (σ - 1) * B) ^ 2 :=
    mul_nonneg hm_pos.le (sq_nonneg _)
  have hD_nn : 0 ≤ D := by
    have h1 : 0 ≤ (σ - 1) * centralTPos P B := mul_nonneg (by linarith) hTp
    have h2 : 0 ≤ (σ + 1) * centralTNeg P A := mul_nonneg (by linarith) hTn
    linarith [hdec]
  have hT_le : centralTPos P B + centralTNeg P A ≤ D / 2 := by
    have h1 : 2 * centralTPos P B ≤ (σ - 1) * centralTPos P B := by nlinarith
    have h2 : 2 * centralTNeg P A ≤ (σ + 1) * centralTNeg P A := by nlinarith
    linarith [hdec]
  refine ⟨hD_nn, hT_le, fun hD2 => ?_⟩
  have hρ1 : 1 ≤ thirdAbsoluteMoment P := hP.one_le_thirdAbsoluteMoment
  have hTsum_eq : centralTPos P B + centralTNeg P A =
      thirdAbsoluteMoment P - m * (A ^ 2 + B ^ 2) := by
    unfold centralTPos centralTNeg
    linarith [posThirdMoment_add_negThirdMoment hP]
  have hm_AB2 : 1 - D / 2 ≤ m * (A + B) ^ 2 := by
    have hAB : A ^ 2 + B ^ 2 ≤ (A + B) ^ 2 := by nlinarith
    have hmAB : m * (A ^ 2 + B ^ 2) ≤ m * (A + B) ^ 2 :=
      mul_le_mul_of_nonneg_left hAB hm_pos.le
    linarith
  have h2mD : 2 - D ≤ (A + B) ^ 2 := by
    have hle : m * (A + B) ^ 2 ≤ (1 / 2) * (A + B) ^ 2 :=
      mul_le_mul_of_nonneg_right hm_le (sq_nonneg _)
    linarith
  exact Real.sqrt_le_iff.mpr ⟨by linarith, h2mD⟩

/-- Under `∀ᵐ x ∂P, |x| ≤ R`, `1 ≤ R` and `thirdAbsoluteMoment P ≤ R`. -/
theorem StandardizedLaw.one_le_and_thirdAbsoluteMoment_le_of_abs_le
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {R : ℝ}
    (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R) :
    1 ≤ R ∧ thirdAbsoluteMoment P ≤ R := by
  have hR_nn : 0 ≤ R := by
    have hae : ∀ᵐ x ∂((P : Measure ℝ).restrict (Set.Ioi 0)), 0 < x ∧ |x| ≤ R := by
      rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards [hR] with x hx hpos using ⟨hpos, hx⟩
    by_contra hneg
    have hlt : R < 0 := not_le.mp hneg
    have hfalse : ∀ᵐ x ∂((P : Measure ℝ).restrict (Set.Ioi 0)), False := by
      filter_upwards [hae] with x ⟨hx0, hxR⟩
      linarith [abs_nonneg x]
    rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero] at hfalse
    exact (ne_of_gt hP.measure_Ioi_zero_pos) hfalse
  have hρ_le : thirdAbsoluteMoment P ≤ R := by
    have hle : (∫ x : ℝ, |x| ^ 3 ∂(P : Measure ℝ)) ≤ ∫ x : ℝ, R * x ^ 2 ∂(P : Measure ℝ) := by
      refine integral_mono_ae hP.integrable_abs_cube (hP.integrable_sq.const_mul R) ?_
      filter_upwards [hR] with x hx
      show |x| ^ 3 ≤ R * x ^ 2
      have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
      calc |x| ^ 3 = |x| * |x| ^ 2 := by ring
        _ = |x| * x ^ 2 := by rw [hsq]
        _ ≤ R * x ^ 2 := mul_le_mul_of_nonneg_right hx (sq_nonneg x)
    rw [integral_const_mul, hP.second_moment_one, mul_one] at hle
    exact hle
  exact ⟨hP.one_le_thirdAbsoluteMoment.trans hρ_le, hρ_le⟩

/-- **Compact-support gap bounds (`sections/core.tex`, line 298):**
for any finite family of disjoint open support gaps `(u_i, v_i) ⊆ [-R, R]` (`0 ≤ R`),
`gapJ G ≤ 2 R`, `|gapJ1 G| ≤ R * gapJ G / 2`, and `|gapJ2 G| ≤ R^2 * gapJ G / 2`. -/
theorem StandardizedLaw.compact_gap_bounds {P : ProbabilityMeasure ℝ}
    {ι : Type*} [Fintype ι] (hP : StandardizedLaw P) (G : FiniteGapFamily P ι)
    {R : ℝ} (hR : 0 ≤ R) (hG : ∀ i, -R ≤ G.u i ∧ G.v i ≤ R) :
    gapJ G ≤ 2 * R ∧
      |gapJ1 G| ≤ R * gapJ G / 2 ∧
      |gapJ2 G| ≤ R ^ 2 * gapJ G / 2 := by
  -- 1. `gapJ G ≤ 2 R * ∫ τ = 2 R`:
  obtain ⟨hτ_int, _, _, hτ_one⟩ := hP.integral_zeroBiasDensity
  have hJ_le : gapJ G ≤ 2 * R := by
    unfold gapJ
    have hF : ∀ i : ι, (G.v i - G.u i) ^ 2 ≤ ∫ _t in G.u i..G.v i, (2 * R : ℝ) := by
      intro i
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have hlen : 0 ≤ G.v i - G.u i := sub_nonneg.mpr (G.le i)
      have h2R : G.v i - G.u i ≤ 2 * R := by linarith [(hG i).1, (hG i).2]
      nlinarith
    have hsum := G.sum_tau_mul_le_integral hP (fun _ => by positivity)
      (hτ_int.mul_const (2 * R)) hF
    rw [integral_mul_const, hτ_one, one_mul] at hsum
    exact hsum
  -- Helper: `∫_u^v (t - u) dt = (v - u)^2 / 2`:
  have hint_lin : ∀ u v : ℝ, (∫ t in u..v, (t - u)) = (v - u) ^ 2 / 2 := by
    intro u v
    have hd (x : ℝ) : HasDerivAt (fun t : ℝ => (t - u) ^ 2 / 2) (x - u) x := by
      convert (((hasDerivAt_id' x).sub_const u).pow 2).div_const 2 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      ((continuous_id.sub continuous_const).intervalIntegrable u v)]
    ring
  -- 2. `|gapJ1 G| ≤ R * gapJ G / 2`:
  have hJ1_abs : |gapJ1 G| ≤ R * gapJ G / 2 := by
    unfold gapJ1 gapJ
    have htri : |∑ i : ι, G.tau i * ∫ t in G.u i..G.v i, (t - G.u i) * t| ≤
        ∑ i : ι, |G.tau i * ∫ t in G.u i..G.v i, (t - G.u i) * t| :=
      Finset.abs_sum_le_sum_abs _ _
    have hterm : ∀ i : ι,
        |G.tau i * ∫ t in G.u i..G.v i, (t - G.u i) * t| ≤
          R * (G.tau i * (G.v i - G.u i) ^ 2) / 2 := by
      intro i
      rw [abs_mul, abs_of_nonneg (G.tau_nonneg hP i)]
      have hib : |∫ t in G.u i..G.v i, (t - G.u i) * t| ≤
          ∫ t in G.u i..G.v i, R * (t - G.u i) := by
        have h1 : |∫ t in G.u i..G.v i, (t - G.u i) * t| ≤
            ∫ t in G.u i..G.v i, |(t - G.u i) * t| := by
          simpa only [Real.norm_eq_abs] using
            intervalIntegral.norm_integral_le_integral_norm
              (f := fun t : ℝ => (t - G.u i) * t) (G.le i)
        refine h1.trans (intervalIntegral.integral_mono_on (G.le i)
          ((show Continuous (fun t : ℝ => |(t - G.u i) * t|) by fun_prop).intervalIntegrable _ _)
          ((show Continuous (fun t : ℝ => R * (t - G.u i)) by fun_prop).intervalIntegrable _ _) ?_)
        intro t ht
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.1), mul_comm]
        have htR : |t| ≤ R := abs_le.mpr ⟨by linarith [(hG i).1, ht.1], by linarith [(hG i).2, ht.2]⟩
        exact mul_le_mul_of_nonneg_right htR (sub_nonneg.mpr ht.1)
      rw [intervalIntegral.integral_const_mul, hint_lin] at hib
      have hmul := mul_le_mul_of_nonneg_left hib (G.tau_nonneg hP i)
      linarith
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
    have hrhs : (∑ i : ι, R * (G.tau i * (G.v i - G.u i) ^ 2) / 2) =
        R * (∑ i : ι, G.tau i * (G.v i - G.u i) ^ 2) / 2 := by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
    exact htri.trans (hsum.trans_eq hrhs)
  -- 3. `|gapJ2 G| ≤ R^2 * gapJ G / 2`:
  have hJ2_abs : |gapJ2 G| ≤ R ^ 2 * gapJ G / 2 := by
    unfold gapJ2 gapJ
    have htri : |∑ i : ι, G.tau i * ∫ t in G.u i..G.v i, (t - G.u i) * t * (|t|)| ≤
        ∑ i : ι, |G.tau i * ∫ t in G.u i..G.v i, (t - G.u i) * t * (|t|)| :=
      Finset.abs_sum_le_sum_abs _ _
    have hterm : ∀ i : ι,
        |G.tau i * ∫ t in G.u i..G.v i, (t - G.u i) * t * (|t|)| ≤
          R ^ 2 * (G.tau i * (G.v i - G.u i) ^ 2) / 2 := by
      intro i
      rw [abs_mul, abs_of_nonneg (G.tau_nonneg hP i)]
      have hib : |∫ t in G.u i..G.v i, (t - G.u i) * t * (|t|)| ≤
          ∫ t in G.u i..G.v i, R ^ 2 * (t - G.u i) := by
        have h1 : |∫ t in G.u i..G.v i, (t - G.u i) * t * (|t|)| ≤
            ∫ t in G.u i..G.v i, |(t - G.u i) * t * (|t|)| := by
          simpa only [Real.norm_eq_abs] using
            intervalIntegral.norm_integral_le_integral_norm
              (f := fun t : ℝ => (t - G.u i) * t * |t|) (G.le i)
        refine h1.trans (intervalIntegral.integral_mono_on (G.le i)
          ((show Continuous (fun t : ℝ => |(t - G.u i) * t * (|t|)|) by fun_prop).intervalIntegrable _ _)
          ((show Continuous (fun t : ℝ => R ^ 2 * (t - G.u i)) by fun_prop).intervalIntegrable _ _) ?_)
        intro t ht
        rw [abs_mul, abs_mul, abs_abs, abs_of_nonneg (sub_nonneg.mpr ht.1)]
        have htR : |t| ≤ R := abs_le.mpr ⟨by linarith [(hG i).1, ht.1], by linarith [(hG i).2, ht.2]⟩
        have ht2 : |t| * |t| ≤ R ^ 2 := by nlinarith [abs_nonneg t]
        calc (t - G.u i) * |t| * |t| = (|t| * |t|) * (t - G.u i) := by ring
          _ ≤ R ^ 2 * (t - G.u i) := mul_le_mul_of_nonneg_right ht2 (sub_nonneg.mpr ht.1)
      rw [intervalIntegral.integral_const_mul, hint_lin] at hib
      have hmul := mul_le_mul_of_nonneg_left hib (G.tau_nonneg hP i)
      linarith
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
    have hrhs : (∑ i : ι, R ^ 2 * (G.tau i * (G.v i - G.u i) ^ 2) / 2) =
        R ^ 2 * (∑ i : ι, G.tau i * (G.v i - G.u i) ^ 2) / 2 := by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
    exact htri.trans (hsum.trans_eq hrhs)
  exact ⟨hJ_le, hJ1_abs, hJ2_abs⟩

/-! ## Unlicensed gap bounds (`C46`–`C48`, `j:local:mom:gap-signs`) -/

/-- **Unlicensed `J_1` bounds (`j:local:mom:gap-signs`, `C46`–`C47`, `sections/acquisition.tex`, line 398):**
for any standardized law `P` with finite fourth moment and any finite family `G` of disjoint
open support gaps (positive, negative, or zero-crossing),
`-fourthMoment P / 6 ≤ gapJ1 G ∧ gapJ1 G ≤ fourthMoment P / 2`. -/
theorem StandardizedLaw.unlicensed_gapJ1_bounds {P : ProbabilityMeasure ℝ}
    {ι : Type*} [Fintype ι] (hP : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ))
    (G : FiniteGapFamily P ι) :
    -fourthMoment P / 6 ≤ gapJ1 G ∧ gapJ1 G ≤ fourthMoment P / 2 := by
  obtain ⟨ht2_int, ht2_val⟩ := hP.integral_sq_mul_zeroBiasDensity h4
  -- Upper bound: `∫_u^v (t - u) t dt ≤ ∫_u^v (3/2) t^2 dt`:
  have hup : gapJ1 G ≤ fourthMoment P / 2 := by
    unfold gapJ1
    have hF : ∀ i : ι, (∫ t in G.u i..G.v i, (t - G.u i) * t) ≤
        ∫ t in G.u i..G.v i, (3 / 2) * t ^ 2 := by
      intro i
      rw [intervalIntegral.integral_const_mul]
      exact (gapKernel1_bounds (G.le i)).2
    have hsum := G.sum_tau_mul_le_integral hP (fun t => by positivity)
      ((ht2_int.const_mul (3 / 2)).congr (Filter.Eventually.of_forall fun t => by dsimp; ring)) hF
    have hrhs : (∫ t : ℝ, zeroBiasDensity P t * ((3 / 2) * t ^ 2)) = fourthMoment P / 2 := by
      have heq : (fun t : ℝ => zeroBiasDensity P t * ((3 / 2) * t ^ 2)) =
          fun t : ℝ => (3 / 2) * (zeroBiasDensity P t * t ^ 2) := by funext t; ring
      rw [heq, integral_const_mul]
      linarith [ht2_val]
    linarith
  -- Lower bound: `-(∫_u^v (t - u) t dt) ≤ ∫_u^v (1/2) t^2 dt`:
  have hlo : -fourthMoment P / 6 ≤ gapJ1 G := by
    have hneg_sum : -gapJ1 G = ∑ i : ι, G.tau i * (-(∫ t in G.u i..G.v i, (t - G.u i) * t)) := by
      unfold gapJ1
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hF : ∀ i : ι, -(∫ t in G.u i..G.v i, (t - G.u i) * t) ≤
        ∫ t in G.u i..G.v i, (1 / 2) * t ^ 2 := by
      intro i
      rw [intervalIntegral.integral_const_mul]
      linarith [(gapKernel1_bounds (G.le i)).1]
    have hsum := G.sum_tau_mul_le_integral hP (fun t => by positivity)
      ((ht2_int.const_mul (1 / 2)).congr (Filter.Eventually.of_forall fun t => by dsimp; ring)) hF
    have hrhs : (∫ t : ℝ, zeroBiasDensity P t * ((1 / 2) * t ^ 2)) = fourthMoment P / 6 := by
      have heq : (fun t : ℝ => zeroBiasDensity P t * ((1 / 2) * t ^ 2)) =
          fun t : ℝ => (1 / 2) * (zeroBiasDensity P t * t ^ 2) := by funext t; ring
      rw [heq, integral_const_mul]
      linarith [ht2_val]
    linarith
  exact ⟨hlo, hup⟩

/-- **Unlicensed `J_2` bound (`j:local:mom:gap-signs`, `C48`, `sections/acquisition.tex`, line 398):**
for any standardized law `P` with finite fifth absolute moment and any finite family `G` of
disjoint open support gaps (positive, negative, or zero-crossing),
`-3 * gapJ2 G ≤ fifthAbsoluteMoment P / 4`. -/
theorem StandardizedLaw.unlicensed_gapJ2_bound {P : ProbabilityMeasure ℝ}
    {ι : Type*} [Fintype ι] (hP : StandardizedLaw P)
    (h5 : Integrable (fun x : ℝ => |x| ^ 5) (P : Measure ℝ))
    (G : FiniteGapFamily P ι) :
    -3 * gapJ2 G ≤ fifthAbsoluteMoment P / 4 := by
  obtain ⟨ht3_int, ht3_val⟩ := hP.integral_abs_cube_mul_zeroBiasDensity h5
  have hneg3 : -3 * gapJ2 G =
      ∑ i : ι, G.tau i * (-3 * ∫ t in G.u i..G.v i, (t - G.u i) * t * |t|) := by
    unfold gapJ2
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hneg3]
  have hsum := G.sum_tau_mul_le_integral hP (fun t => by positivity) ht3_int
    fun i => neg_three_mul_gapKernel2_le (G.le i)
  linarith [ht3_val]

/-! ## Negative-gap charge (`C49`–`C50`, `j:local:mom:oldgap`) -/

/-- **General negative-gap charge (`j:local:mom:oldgap`, `C49`, `sections/acquisition.tex`, lines 402–413):**
under `∀ᵐ x ∂P, |x| ≤ R`, `-R ≤ u_i`, `0 < r ≤ thirdAbsoluteMoment P`, `0 ≤ Γ`, and
`∀ v ∈ Set.Icc r R, max (negGapPrimitive R r v / v^2) 0 ≤ Γ`,
`3 * (ρ * gapJ1 G - gapJ2 G) ≤ (3 / 8) * ρ^2 * gapJ G + (3 / 2) * Γ * (ρ - γ)`. -/
theorem StandardizedLaw.negative_gap_charge {P : ProbabilityMeasure ℝ}
    {ι : Type*} [Fintype ι] (hP : StandardizedLaw P) (G : FiniteGapFamily P ι)
    {R r Γ : ℝ} (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    (hG_lo : ∀ i, -R ≤ G.u i)
    (hr_pos : 0 < r) (hr_rho : r ≤ thirdAbsoluteMoment P)
    (hΓ_nn : 0 ≤ Γ)
    (hΓ : ∀ v ∈ Set.Icc r R, max (negGapPrimitive R r v / v ^ 2) 0 ≤ Γ) :
    3 * (thirdAbsoluteMoment P * gapJ1 G - gapJ2 G) ≤
      (3 / 8) * thirdAbsoluteMoment P ^ 2 * gapJ G +
        (3 / 2) * Γ * (thirdAbsoluteMoment P - thirdSignedMoment P) := by
  set ρ := thirdAbsoluteMoment P
  have ⟨hR1, hρR⟩ := hP.one_le_and_thirdAbsoluteMoment_le_of_abs_le hR
  have hrR : r ≤ R := hr_rho.trans hρR
  -- Closed-form globally continuous nonnegative upper kernel on `[0, ∞)`:
  set g_neg : ℝ → ℝ := fun y => max ((R - y) * (y - r)) 0 * max y 0
  have hg_cont : Continuous g_neg := by fun_prop
  have hg_nn : ∀ y : ℝ, 0 ≤ g_neg y := fun y => by positivity
  -- Primitive bound `∫_0^v g_neg ≤ Γ * v^2` for all `v ∈ [0, R]`:
  have hg_prim_le : ∀ v ∈ Set.Icc (0 : ℝ) R, (∫ y in (0 : ℝ)..v, g_neg y) ≤ Γ * v ^ 2 := by
    intro v hv
    by_cases hvr : v ≤ r
    · have hzero : EqOn g_neg (fun _ => (0 : ℝ)) (Set.uIcc 0 v) := by
        intro y hy
        rw [Set.uIcc_of_le hv.1] at hy
        dsimp [g_neg]
        have h1 : (R - y) * (y - r) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith [hy.2, hvr, hrR]) (by linarith [hy.2, hvr])
        rw [max_eq_right h1, zero_mul]
      rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
      positivity
    · have hrv : r < v := not_le.mp hvr
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable 0 r) (hg_cont.intervalIntegrable r v)]
      have hzero : EqOn g_neg (fun _ => (0 : ℝ)) (Set.uIcc 0 r) := by
        intro y hy
        rw [Set.uIcc_of_le hr_pos.le] at hy
        dsimp [g_neg]
        have h1 : (R - y) * (y - r) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith [hy.2, hrR]) (by linarith [hy.2])
        rw [max_eq_right h1, zero_mul]
      have hpoly : EqOn g_neg (fun y => (R - y) * y * (y - r)) (Set.uIcc r v) := by
        intro y hy
        rw [Set.uIcc_of_le hrv.le] at hy
        dsimp [g_neg]
        have h1 : 0 ≤ (R - y) * (y - r) :=
          mul_nonneg (by linarith [hy.2, hv.2]) (by linarith [hy.1])
        have h2 : 0 ≤ y := hr_pos.le.trans hy.1
        rw [max_eq_left h1, max_eq_left h2]
        ring
      rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero, zero_add,
        intervalIntegral.integral_congr hpoly, certAtlasA4GammaInt,
        ← negGapPrimitive_eq_grouped]
      have hv_pos : 0 < v := hr_pos.trans hrv
      have hv2_pos : 0 < v ^ 2 := sq_pos_of_pos hv_pos
      have hdiv : negGapPrimitive R r v / v ^ 2 ≤ Γ :=
        (le_max_left _ _).trans (hΓ v ⟨hrv.le, hv.2⟩)
      exact (div_le_iff₀ hv2_pos).mp hdiv
  -- Apply `neg_tail_tonelli` at `a = 0` to `g_neg`:
  have hae_Iic : ∀ᵐ x ∂((P : Measure ℝ).restrict (Set.Iic 0)), (-x) ∈ Set.Icc (0 : ℝ) R := by
    rw [ae_restrict_iff' measurableSet_Iic]
    filter_upwards [hR] with x hx hx0
    exact ⟨by linarith [Set.mem_Iic.mp hx0], by linarith [(abs_le.mp hx).1]⟩
  have hint_P : IntegrableOn (fun x : ℝ => (-x) * ∫ y in (0 : ℝ)..(-x), g_neg y)
      (Set.Iic (-0)) (P : Measure ℝ) := by
    rw [neg_zero]
    have hcont_P : Continuous (fun x : ℝ => (-x) * ∫ y in (0 : ℝ)..(-x), g_neg y) := by
      -- Since `g_neg` is continuous, prove `AEStronglyMeasurable` via explicit primitive or `intervalIntegral`:
      have hprim : Continuous (fun v : ℝ => ∫ y in (0 : ℝ)..v, g_neg y) :=
        intervalIntegral.continuous_primitive (fun a b => hg_cont.intervalIntegrable a b) 0
      exact continuous_neg.mul (hprim.comp continuous_neg)
    refine (hP.integrable_abs_cube.restrict.const_mul Γ).mono' hcont_P.aestronglyMeasurable ?_
    filter_upwards [hae_Iic] with x hx
    have hint_nn : 0 ≤ ∫ y in (0 : ℝ)..(-x), g_neg y :=
      intervalIntegral.integral_nonneg hx.1 fun y _ => hg_nn y
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx.1 hint_nn),
      abs_of_nonpos (by linarith [hx.1])]
    calc (-x) * (∫ y in (0 : ℝ)..(-x), g_neg y)
        ≤ (-x) * (Γ * (-x) ^ 2) := mul_le_mul_of_nonneg_left (hg_prim_le (-x) hx) hx.1
      _ = Γ * (-x) ^ 3 := by ring
  obtain ⟨hn_int, hn_eq⟩ := hP.neg_tail_tonelli le_rfl hg_cont.continuousOn
    (fun y _ => hg_nn y) hint_P
  rw [neg_zero] at hn_int hn_eq
  -- Bound the negative-tail integral by `Γ * negThirdMoment P`:
  have hneg_tail_le : (∫ t in Set.Iio (0 : ℝ), zeroBiasDensity P t * g_neg (-t)) ≤
      Γ * (thirdAbsoluteMoment P - thirdSignedMoment P) / 2 := by
    rw [hn_eq, setIntegral_Iic_zero_eq_Iio_of_zero (by norm_num)]
    have hle : (∫ x in Set.Iic (0 : ℝ), ((-x) * ∫ y in (0 : ℝ)..(-x), g_neg y) ∂(P : Measure ℝ)) ≤
        ∫ x in Set.Iic (0 : ℝ), (Γ * |x| ^ 3) ∂(P : Measure ℝ) := by
      rw [neg_zero] at hint_P
      refine integral_mono_ae hint_P (hP.integrable_abs_cube.const_mul Γ).integrableOn ?_
      filter_upwards [hae_Iic] with x hx
      show (-x) * (∫ y in (0 : ℝ)..(-x), g_neg y) ≤ Γ * |x| ^ 3
      rw [abs_of_nonpos (by linarith [hx.1])]
      calc (-x) * (∫ y in (0 : ℝ)..(-x), g_neg y)
          ≤ (-x) * (Γ * (-x) ^ 2) := mul_le_mul_of_nonneg_left (hg_prim_le (-x) hx) hx.1
        _ = Γ * (-x) ^ 3 := by ring
    rw [setIntegral_Iic_zero_eq_Iio_of_zero (by norm_num),
      setIntegral_Iic_zero_eq_Iio_of_zero (by norm_num), integral_const_mul] at hle
    change _ ≤ Γ * negThirdMoment P at hle
    rw [negThirdMoment_eq hP] at hle
    linarith
  -- Per-gap decomposition of `ρ * ∫_{u_i}^{v_i} (t - u_i) t - ∫_{u_i}^{v_i} (t - u_i) t |t|`:
  have hgap_split : ∀ i : ι,
      G.tau i * (ρ * (∫ t in G.u i..G.v i, (t - G.u i) * t) -
          ∫ t in G.u i..G.v i, (t - G.u i) * t * |t|) ≤
        (1 / 8) * ρ ^ 2 * (G.tau i * (G.v i - G.u i) ^ 2) +
          ∫ t in Set.Ioo (G.u i) (G.v i) ∩ Set.Iio 0, zeroBiasDensity P t * g_neg (-t) := by
    intro i
    set u := G.u i
    set v := G.v i
    have huv : u ≤ v := G.le i
    have huR : -R ≤ u := hG_lo i
    have hcomb : ρ * (∫ t in u..v, (t - u) * t) - (∫ t in u..v, (t - u) * t * |t|) =
        ∫ t in u..v, (t - u) * t * (ρ - |t|) := by
      have hi1 : IntervalIntegrable (fun t : ℝ => ρ * ((t - u) * t)) volume u v :=
        ((show Continuous (fun t : ℝ => (t - u) * t) by fun_prop).const_mul ρ).intervalIntegrable u v
      have hi2 : IntervalIntegrable (fun t : ℝ => (t - u) * t * |t|) volume u v :=
        (show Continuous (fun t : ℝ => (t - u) * t * |t|) by fun_prop).intervalIntegrable u v
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hi1 hi2]
      exact intervalIntegral.integral_congr fun t _ => by ring
    rw [hcomb]
    -- Helper on any positive part `[c, v]` with `u ≤ c ≤ v` and `0 ≤ c`:
    have hpos_part : ∀ {c : ℝ}, u ≤ c → c ≤ v → 0 ≤ c →
        (∫ t in c..v, (t - u) * t * (ρ - |t|)) ≤ (1 / 8) * ρ ^ 2 * (v - u) ^ 2 := by
      intro c huc hcv hc0
      have h1 : (∫ t in c..v, (t - u) * t * (ρ - |t|)) ≤
          ∫ t in c..v, (ρ ^ 2 / 4) * (t - u) := by
        refine intervalIntegral.integral_mono_on hcv
          ((show Continuous (fun t : ℝ => (t - u) * t * (ρ - |t|)) by fun_prop).intervalIntegrable c v)
          ((show Continuous (fun t : ℝ => (ρ ^ 2 / 4) * (t - u)) by fun_prop).intervalIntegrable c v) ?_
        intro t ht
        have ht0 : 0 ≤ t := hc0.trans ht.1
        have htu : 0 ≤ t - u := sub_nonneg.mpr (huc.trans ht.1)
        rw [abs_of_nonneg ht0]
        have hsq : t * (ρ - t) ≤ ρ ^ 2 / 4 := by nlinarith [sq_nonneg (t - ρ / 2)]
        calc (t - u) * t * (ρ - t) = (t * (ρ - t)) * (t - u) := by ring
          _ ≤ (ρ ^ 2 / 4) * (t - u) := mul_le_mul_of_nonneg_right hsq htu
      have hd (x : ℝ) : HasDerivAt (fun t : ℝ => (t - u) ^ 2 / 2) (x - u) x := by
        convert (((hasDerivAt_id' x).sub_const u).pow 2).div_const 2 using 1; ring
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
          ((continuous_id.sub continuous_const).intervalIntegrable c v)] at h1
      have hcu2 : 0 ≤ (c - u) ^ 2 := sq_nonneg _
      have hρ2 : 0 ≤ ρ ^ 2 := sq_nonneg _
      nlinarith
    -- Helper on any negative part `[u, d]` with `u ≤ d ≤ v` and `d ≤ 0`:
    have hneg_part : ∀ {d : ℝ}, u ≤ d → d ≤ v → d ≤ 0 →
        G.tau i * (∫ t in u..d, (t - u) * t * (ρ - |t|)) ≤
          ∫ t in Set.Ioo u d, zeroBiasDensity P t * g_neg (-t) := by
      intro d hud hdv hd0
      have h1 : (∫ t in u..d, (t - u) * t * (ρ - |t|)) ≤ ∫ t in u..d, g_neg (-t) := by
        refine intervalIntegral.integral_mono_on hud
          ((show Continuous (fun t : ℝ => (t - u) * t * (ρ - |t|)) by fun_prop).intervalIntegrable u d)
          ((hg_cont.comp continuous_neg).intervalIntegrable u d) ?_
        intro t ht
        have ht0 : t ≤ 0 := ht.2.trans hd0
        rw [abs_of_nonpos ht0]
        set y := -t
        have hy0 : 0 ≤ y := by dsimp [y]; linarith
        have htu : 0 ≤ t - u := sub_nonneg.mpr ht.1
        have h_id : (t - u) * t * (ρ - -t) = ((-u) - y) * y * (y - ρ) := by
          dsimp [y]; ring
        rw [h_id]
        dsimp [g_neg]
        change ((-u) - y) * y * (y - ρ) ≤ max ((R - y) * (y - r)) 0 * max y 0
        rw [max_eq_left hy0]
        by_cases hyr : y ≤ r
        · have hlhs : ((-u) - y) * y * (y - ρ) ≤ 0 := by
            have h_yr : y - ρ ≤ 0 := by linarith [hr_rho]
            have h_uy : 0 ≤ (-u) - y := by dsimp [y]; linarith
            exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h_uy hy0) h_yr
          exact hlhs.trans (by positivity)
        · have hyr' : r < y := not_le.mp hyr
          have hyR : y ≤ R := by dsimp [y]; linarith [ht.1, huR]
          have hmax : 0 ≤ (R - y) * (y - r) :=
            mul_nonneg (sub_nonneg.mpr hyR) (sub_nonneg.mpr hyr'.le)
          rw [max_eq_left hmax]
          have h_uy : (-u) - y ≤ R - y := by linarith [huR]
          have h_yr : y - ρ ≤ y - r := by linarith [hr_rho]
          have h_yr0 : 0 ≤ y - ρ ∨ y - ρ < 0 := le_or_gt 0 (y - ρ)
          rcases h_yr0 with h_yr_nn | h_yr_neg
          · calc ((-u) - y) * y * (y - ρ)
                ≤ (R - y) * y * (y - ρ) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_uy hy0) h_yr_nn
              _ ≤ (R - y) * y * (y - r) :=
                  mul_le_mul_of_nonneg_left h_yr (mul_nonneg (sub_nonneg.mpr hyR) hy0)
              _ = (R - y) * (y - r) * y := by ring
          · have hlhs : ((-u) - y) * y * (y - ρ) ≤ 0 := by
              have h_uy0 : 0 ≤ (-u) - y := by dsimp [y]; linarith
              exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h_uy0 hy0) h_yr_neg.le
            exact hlhs.trans (mul_nonneg hmax hy0)
      have hmul := mul_le_mul_of_nonneg_left h1 (G.tau_nonneg hP i)
      have hrhs : G.tau i * (∫ t in u..d, g_neg (-t)) =
          ∫ t in Set.Ioo u d, zeroBiasDensity P t * g_neg (-t) := by
        rw [intervalIntegral.integral_of_le hud, ← integral_const_mul,
          ← integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
        dsimp [FiniteGapFamily.tau]
        rw [zeroBiasDensity_eq_on_gap (G.support_gap i) ⟨ht.1, ht.2.trans hdv⟩]
      exact hmul.trans_eq hrhs
    -- Dispatch on sign of `u` and `v`:
    by_cases hu0 : 0 ≤ u
    · have hp := mul_le_mul_of_nonneg_left (hpos_part le_rfl huv hu0) (G.tau_nonneg hP i)
      have hinter : Set.Ioo u v ∩ Set.Iio 0 = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun t ⟨ht1, ht2⟩ =>
          not_lt.mpr (hu0.trans ht1.1.le) ht2
      rw [hinter, setIntegral_empty]
      linarith
    · have hu_neg : u < 0 := not_le.mp hu0
      by_cases hv0 : v ≤ 0
      · have hn := hneg_part huv le_rfl hv0
        have hinter : Set.Ioo u v ∩ Set.Iio 0 = Set.Ioo u v :=
          Set.inter_eq_left.mpr fun t ht => lt_of_lt_of_le ht.2 hv0
        rw [hinter]
        have hpos_nn : 0 ≤ (1 / 8) * ρ ^ 2 * (G.tau i * (v - u) ^ 2) :=
          mul_nonneg (by positivity) (mul_nonneg (G.tau_nonneg hP i) (sq_nonneg _))
        linarith
      · have hv_pos : 0 < v := not_le.mp hv0
        have hi_all : ∀ a b : ℝ,
            IntervalIntegrable (fun t : ℝ => (t - u) * t * (ρ - |t|)) volume a b :=
          fun a b => (show Continuous (fun t : ℝ => (t - u) * t * (ρ - |t|)) by fun_prop).intervalIntegrable a b
        rw [← intervalIntegral.integral_add_adjacent_intervals (hi_all u 0) (hi_all 0 v),
          mul_add]
        have hn := hneg_part hu_neg.le hv_pos.le le_rfl
        have hp := mul_le_mul_of_nonneg_left (hpos_part hu_neg.le hv_pos.le le_rfl)
          (G.tau_nonneg hP i)
        have hinter : Set.Ioo u v ∩ Set.Iio 0 = Set.Ioo u 0 := by
          ext t
          simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iio]
          exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, lt_trans h2 hv_pos⟩, h2⟩⟩
        rw [hinter]
        linarith
  -- Sum over all `i : ι` and bound the disjoint negative union on `Set.Iio 0`:
  have hlhs_eq : ρ * gapJ1 G - gapJ2 G =
      ∑ i : ι, G.tau i * (ρ * (∫ t in G.u i..G.v i, (t - G.u i) * t) -
          ∫ t in G.u i..G.v i, (t - G.u i) * t * |t|) := by
    unfold gapJ1 gapJ2
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hsum_step := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hgap_split i
  rw [Finset.sum_add_distrib] at hsum_step
  have hpos_sum : (∑ i : ι, (1 / 8) * ρ ^ 2 * (G.tau i * (G.v i - G.u i) ^ 2)) =
      (1 / 8) * ρ ^ 2 * gapJ G := by
    unfold gapJ
    rw [← Finset.mul_sum]
  have hdisj_neg : Pairwise fun i j : ι =>
      Disjoint (Set.Ioo (G.u i) (G.v i) ∩ Set.Iio 0) (Set.Ioo (G.u j) (G.v j) ∩ Set.Iio 0) :=
    fun i j hij => (G.pairwise_disjoint hij).mono Set.inter_subset_left Set.inter_subset_left
  have hsub_neg : (⋃ i : ι, Set.Ioo (G.u i) (G.v i) ∩ Set.Iio 0) ⊆ Set.Iio 0 :=
    Set.iUnion_subset fun _ => Set.inter_subset_right
  have hneg_sum : (∑ i : ι, ∫ t in Set.Ioo (G.u i) (G.v i) ∩ Set.Iio 0,
      zeroBiasDensity P t * g_neg (-t)) ≤
      ∫ t in Set.Iio (0 : ℝ), zeroBiasDensity P t * g_neg (-t) := by
    rw [← tsum_fintype (L := SummationFilter.unconditional _), ← integral_iUnion
      (fun _ => measurableSet_Ioo.inter measurableSet_Iio) hdisj_neg (hn_int.mono_set hsub_neg)]
    refine setIntegral_mono_set hn_int ?_ (Filter.Eventually.of_forall hsub_neg)
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Iio]
    exact Filter.Eventually.of_forall fun t _ =>
      mul_nonneg (hP.zeroBiasDensity_nonneg t) (hg_nn (-t))
  linarith [hlhs_eq, hsum_step, hpos_sum, hneg_sum, hneg_tail_le]

/-- **Universal negative-gap charge across `R ≤ 6` (`j:local:mom:oldgap`, `C49`–`C50`,
`sections/acquisition.tex`, lines 415–422):**
for every standardized law `P` with `∀ᵐ x ∂P, |x| ≤ R`, `R ≤ 6`, and finite family `G` of
disjoint open support gaps with `-R ≤ u_i`,
`3 * (ρ * gapJ1 G - gapJ2 G) ≤ (3 / 8) * ρ^2 * gapJ G + (15 / 4) * (ρ - γ)`. -/
theorem StandardizedLaw.universal_negative_gap_charge_le_six {P : ProbabilityMeasure ℝ}
    {ι : Type*} [Fintype ι] (hP : StandardizedLaw P) (G : FiniteGapFamily P ι)
    {R : ℝ} (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R) (hR6 : R ≤ 6)
    (hG_lo : ∀ i, -R ≤ G.u i) :
    3 * (thirdAbsoluteMoment P * gapJ1 G - gapJ2 G) ≤
      (3 / 8) * thirdAbsoluteMoment P ^ 2 * gapJ G +
        (15 / 4) * (thirdAbsoluteMoment P - thirdSignedMoment P) := by
  have h := hP.negative_gap_charge G hR hG_lo zero_lt_one hP.one_le_thirdAbsoluteMoment
    (by norm_num : (0 : ℝ) ≤ 5 / 2)
    (fun v hv => max_negGapPrimitive_div_sq_le_five_halves le_rfl hR6 hv)
  linarith

/-! ## Central and outer gap bounds after licensing (`j:core:outer-gaps`, `j:local:mom:outer`) -/

/-- Helper identifying outer-tail integrals on `[B, ∞)` and `(-∞, -A]` with `centralTPos`,
`centralTNeg`, `centralRPos`, and `centralRNeg` when `P(Set.Ioo (-A) B) = 0`. -/
theorem StandardizedLaw.outer_tail_moment_identities {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hgap : (P : Measure ℝ) (Set.Ioo (-A) B) = 0) :
    (∫ x in Set.Ici B, x * (x - B) ^ 2 ∂(P : Measure ℝ)) =
        centralTPos P B - 2 * B * centralRPos P B ∧
      (∫ x in Set.Iic (-A), (-x) * ((-x) - A) ^ 2 ∂(P : Measure ℝ)) =
        centralTNeg P A - 2 * A * centralRNeg P A ∧
      (∫ x in Set.Ici B, x * (x ^ 2 - B ^ 2) ∂(P : Measure ℝ)) = centralTPos P B ∧
      (∫ x in Set.Iic (-A), (-x) * ((-x) ^ 2 - A ^ 2) ∂(P : Measure ℝ)) = centralTNeg P A := by
  -- Helper: for any `f` with `f 0 = 0`, `∫_{Ici B} f = ∫_{Ioi 0} f` and `∫_{Iic (-A)} f = ∫_{Iio 0} f`.
  have hpos_eq : ∀ {f : ℝ → ℝ}, f 0 = 0 →
      (∫ x in Set.Ici B, f x ∂(P : Measure ℝ)) = ∫ x in Set.Ioi (0 : ℝ), f x ∂(P : Measure ℝ) := by
    intro f hf0
    rcases eq_or_lt_of_le hB with rfl | hB_pos
    · exact setIntegral_Ici_zero_eq_Ioi_of_zero hf0
    · have hunion : Set.Ioi (0 : ℝ) = Set.Ioo 0 B ∪ Set.Ici B := by
        ext x
        simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
        exact ⟨fun hx => lt_or_ge x B |>.imp_left (⟨hx, ·⟩),
          fun h => h.elim (·.1) (lt_of_lt_of_le hB_pos)⟩
      have hnull : (P : Measure ℝ) (Set.Ioo 0 B) = 0 :=
        measure_mono_null (fun x hx =>
          show x ∈ Set.Ioo (-A) B from ⟨lt_of_le_of_lt (by linarith) hx.1, hx.2⟩) hgap
      have hzero : ∀ᵐ x ∂((P : Measure ℝ).restrict (Set.Ioo 0 B)), f x = 0 := by
        rw [Measure.restrict_eq_zero.mpr hnull]
        simp
      rw [hunion, Set.union_comm, integral_union_eq_left_of_ae hzero]
  have hneg_eq : ∀ {f : ℝ → ℝ}, f 0 = 0 →
      (∫ x in Set.Iic (-A), f x ∂(P : Measure ℝ)) = ∫ x in Set.Iio (0 : ℝ), f x ∂(P : Measure ℝ) := by
    intro f hf0
    rcases eq_or_lt_of_le hA with rfl | hA_pos
    · rw [neg_zero]; exact setIntegral_Iic_zero_eq_Iio_of_zero hf0
    · have hunion : Set.Iio (0 : ℝ) = Set.Ioo (-A) 0 ∪ Set.Iic (-A) := by
        ext x
        simp only [Set.mem_Iio, Set.mem_union, Set.mem_Ioo, Set.mem_Iic]
        exact ⟨fun hx => lt_or_ge (-A) x |>.imp_left (⟨·, hx⟩),
          fun h => h.elim (·.2) fun hle => lt_of_le_of_lt hle (by linarith)⟩
      have hnull : (P : Measure ℝ) (Set.Ioo (-A) 0) = 0 :=
        measure_mono_null (fun x hx =>
          show x ∈ Set.Ioo (-A) B from ⟨hx.1, lt_of_lt_of_le hx.2 hB⟩) hgap
      have hzero : ∀ᵐ x ∂((P : Measure ℝ).restrict (Set.Ioo (-A) 0)), f x = 0 := by
        rw [Measure.restrict_eq_zero.mpr hnull]
        simp
      rw [hunion, Set.union_comm, integral_union_eq_left_of_ae hzero]
  -- Evaluate the four `Set.Ioi 0` / `Set.Iio 0` integrals:
  have hi_neg_id : Integrable (fun x : ℝ => -x) ((P : Measure ℝ).restrict (Set.Iio 0)) :=
    hP.integrable_id.neg.restrict
  have h1 : (∫ x in Set.Ioi (0 : ℝ), x * (x - B) ^ 2 ∂(P : Measure ℝ)) =
      centralTPos P B - 2 * B * centralRPos P B := by
    have hc : EqOn (fun x : ℝ => x * (x - B) ^ 2)
        (fun x : ℝ => (1 : ℝ) * |x| ^ 3 + (-2 * B) * x ^ 2 + B ^ 2 * x) (Set.Ioi 0) := by
      intro x hx; dsimp only; rw [abs_of_pos hx]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hc,
      integral_lin3 hP.integrable_abs_cube.restrict hP.integrable_sq.restrict
        hP.integrable_id.restrict]
    unfold centralTPos centralRPos posThirdMoment posSecondMoment halfAbsMean
    ring
  have h2 : (∫ x in Set.Iio (0 : ℝ), (-x) * ((-x) - A) ^ 2 ∂(P : Measure ℝ)) =
      centralTNeg P A - 2 * A * centralRNeg P A := by
    have hc : EqOn (fun x : ℝ => (-x) * ((-x) - A) ^ 2)
        (fun x : ℝ => (1 : ℝ) * |x| ^ 3 + (-2 * A) * x ^ 2 + A ^ 2 * (-x)) (Set.Iio 0) := by
      intro x hx; dsimp only; rw [abs_of_neg hx]; ring
    rw [setIntegral_congr_fun measurableSet_Iio hc,
      integral_lin3 hP.integrable_abs_cube.restrict hP.integrable_sq.restrict hi_neg_id,
      hP.integral_neg_Iio_eq_halfAbsMean]
    unfold centralTNeg centralRNeg negThirdMoment negSecondMoment
    ring
  have h3 : (∫ x in Set.Ioi (0 : ℝ), x * (x ^ 2 - B ^ 2) ∂(P : Measure ℝ)) = centralTPos P B := by
    have hc : EqOn (fun x : ℝ => x * (x ^ 2 - B ^ 2))
        (fun x : ℝ => (1 : ℝ) * |x| ^ 3 + (-B ^ 2) * x) (Set.Ioi 0) := by
      intro x hx; dsimp only; rw [abs_of_pos hx]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hc,
      integral_lin2 hP.integrable_abs_cube.restrict hP.integrable_id.restrict]
    unfold centralTPos posThirdMoment halfAbsMean
    ring
  have h4 : (∫ x in Set.Iio (0 : ℝ), (-x) * ((-x) ^ 2 - A ^ 2) ∂(P : Measure ℝ)) =
      centralTNeg P A := by
    have hc : EqOn (fun x : ℝ => (-x) * ((-x) ^ 2 - A ^ 2))
        (fun x : ℝ => (1 : ℝ) * |x| ^ 3 + (-A ^ 2) * (-x)) (Set.Iio 0) := by
      intro x hx; dsimp only; rw [abs_of_neg hx]; ring
    rw [setIntegral_congr_fun measurableSet_Iio hc,
      integral_lin2 hP.integrable_abs_cube.restrict hi_neg_id,
      hP.integral_neg_Iio_eq_halfAbsMean]
    unfold centralTNeg negThirdMoment
    ring
  exact ⟨(hpos_eq (by norm_num)).trans h1, (hneg_eq (by norm_num)).trans h2,
    (hpos_eq (by norm_num)).trans h3, (hneg_eq (by norm_num)).trans h4⟩

/-- **Outer-gap `J` bounds (`j:core:outer-gaps`, `sections/core.tex`, line 206):**
for positive outer gaps `G_pos` (`B ≤ u_i`) and negative outer gaps `G_neg` (`v_j ≤ -A`)
when `P(Set.Ioo (-A) B) = 0` (`0 ≤ A`, `0 ≤ B`),
`gapJ G_pos ≤ T_+ - 2 B R_+` and `gapJ G_neg ≤ T_- - 2 A R_-`. -/
theorem StandardizedLaw.outer_gapJ_bounds {P : ProbabilityMeasure ℝ}
    {ι_pos ι_neg : Type*} [Fintype ι_pos] [Fintype ι_neg]
    (hP : StandardizedLaw P) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hgap : (P : Measure ℝ) (Set.Ioo (-A) B) = 0)
    (G_pos : FiniteGapFamily P ι_pos) (hG_pos : ∀ i, B ≤ G_pos.u i)
    (G_neg : FiniteGapFamily P ι_neg) (hG_neg : ∀ j, G_neg.v j ≤ -A) :
    gapJ G_pos ≤ centralTPos P B - 2 * B * centralRPos P B ∧
      gapJ G_neg ≤ centralTNeg P A - 2 * A * centralRNeg P A := by
  obtain ⟨hid_pos, hid_neg, _, _⟩ := hP.outer_tail_moment_identities hA hB hgap
  have hftc_shift : ∀ c x : ℝ, (∫ t in c..x, 2 * (t - c)) = (x - c) ^ 2 := by
    intro c x
    have hd (y : ℝ) : HasDerivAt (fun t : ℝ => (t - c) ^ 2) (2 * (y - c)) y := by
      convert ((hasDerivAt_id' y).sub_const c).pow 2 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
      ((show Continuous (fun t : ℝ => 2 * (t - c)) by fun_prop).intervalIntegrable c x)]
    ring
  -- Positive outer gaps:
  have hi_pos : IntegrableOn (fun x : ℝ => x * ∫ t in B..x, 2 * (t - B))
      (Set.Ici B) (P : Measure ℝ) := by
    have heq : (fun x : ℝ => x * ∫ t in B..x, 2 * (t - B)) =
        fun x : ℝ => (x ^ 3 - 2 * B * x ^ 2) + B ^ 2 * x := by
      funext x; rw [hftc_shift]; ring
    rw [heq]
    exact ((hP.integrable_cube.sub (hP.integrable_sq.const_mul (2 * B))).add
      (hP.integrable_id.const_mul (B ^ 2))).integrableOn
  obtain ⟨hp_int, hp_eq⟩ := hP.pos_tail_tonelli hB
    (show Continuous (fun t : ℝ => 2 * (t - B)) by fun_prop).continuousOn
    (fun t ht => by linarith) hi_pos
  have hF_pos : ∀ i : ι_pos, (G_pos.v i - G_pos.u i) ^ 2 ≤
      ∫ t in G_pos.u i..G_pos.v i, 2 * (t - B) := by
    intro i
    have hd (y : ℝ) : HasDerivAt (fun t : ℝ => (t - B) ^ 2) (2 * (y - B)) y := by
      convert ((hasDerivAt_id' y).sub_const B).pow 2 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
      ((show Continuous (fun t : ℝ => 2 * (t - B)) by fun_prop).intervalIntegrable _ _)]
    nlinarith [hG_pos i, G_pos.le i]
  have hpos_le : gapJ G_pos ≤ centralTPos P B - 2 * B * centralRPos P B := by
    unfold gapJ
    have hsum := G_pos.sum_tau_mul_le_setIntegral hP measurableSet_Ioi
      (fun i _ ht => lt_of_le_of_lt (hG_pos i) ht.1)
      (fun t ht => by have : B < t := ht; linarith) hp_int hF_pos
    have hrhs : (∫ x in Set.Ici B, (x * ∫ t in B..x, 2 * (t - B)) ∂(P : Measure ℝ)) =
        centralTPos P B - 2 * B * centralRPos P B := by
      simp_rw [hftc_shift]
      exact hid_pos
    linarith [hp_eq]
  -- Negative outer gaps:
  have hi_neg : IntegrableOn (fun x : ℝ => (-x) * ∫ u in A..(-x), 2 * (u - A))
      (Set.Iic (-A)) (P : Measure ℝ) := by
    have heq : (fun x : ℝ => (-x) * ∫ u in A..(-x), 2 * (u - A)) =
        fun x : ℝ => (-x ^ 3 - 2 * A * x ^ 2) - A ^ 2 * x := by
      funext x; rw [hftc_shift]; ring
    rw [heq]
    exact ((hP.integrable_cube.neg.sub (hP.integrable_sq.const_mul (2 * A))).sub
      (hP.integrable_id.const_mul (A ^ 2))).integrableOn
  obtain ⟨hn_int, hn_eq⟩ := hP.neg_tail_tonelli hA
    (show Continuous (fun u : ℝ => 2 * (u - A)) by fun_prop).continuousOn
    (fun u hu => by linarith) hi_neg
  have hF_neg : ∀ j : ι_neg, (G_neg.v j - G_neg.u j) ^ 2 ≤
      ∫ t in G_neg.u j..G_neg.v j, 2 * (-t - A) := by
    intro j
    have hd (y : ℝ) : HasDerivAt (fun t : ℝ => -(-t - A) ^ 2) (2 * (-y - A)) y := by
      convert (((hasDerivAt_id' y).neg.sub_const A).pow 2).neg using 1
      dsimp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
      ((show Continuous (fun t : ℝ => 2 * (-t - A)) by fun_prop).intervalIntegrable _ _)]
    nlinarith [hG_neg j, G_neg.le j]
  have hneg_le : gapJ G_neg ≤ centralTNeg P A - 2 * A * centralRNeg P A := by
    unfold gapJ
    have hsum := G_neg.sum_tau_mul_le_setIntegral hP measurableSet_Iio
      (fun j _ ht => lt_of_lt_of_le ht.2 (hG_neg j))
      (fun t ht => by have : t < -A := ht; linarith) hn_int hF_neg
    have hrhs : (∫ x in Set.Iic (-A), ((-x) * ∫ u in A..(-x), 2 * (u - A)) ∂(P : Measure ℝ)) =
        centralTNeg P A - 2 * A * centralRNeg P A := by
      simp_rw [hftc_shift]
      exact hid_neg
    linarith [hn_eq]
  exact ⟨hpos_le, hneg_le⟩

/-- **Outer-gap `J_1` and completed-square `3(ρ J_1 - J_2)` bounds
(`j:local:mom:outer`, `sections/acquisition.tex`, lines 426–431):**
for positive outer gaps `G_pos` in `[B, R]` and negative outer gaps `G_neg` in `[-R, -A]`
when `P(Set.Ioo (-A) B) = 0` (`0 ≤ A`, `0 ≤ B`) and `∀ᵐ x ∂P, |x| ≤ R`:
1. `-R * T_- / 2 ≤ gapJ1 G_pos + gapJ1 G_neg ≤ R * T_+ / 2`,
2. if `R ≤ 6` and `(√10 - 1) * T_+ + (√10 + 1) * T_- ≤ d_o`, then
   `-(75 / 104) * d_o ≤ gapJ1 G_pos + gapJ1 G_neg ≤ (3 / 2) * d_o`,
3. `3 * (ρ * (gapJ1 G_pos + gapJ1 G_neg) - (gapJ2 G_pos + gapJ2 G_neg)) ≤ (3 / 8) * ((max (ρ - B) 0)^2 * T_+ + (R - ρ)^2 * T_-)`. -/
theorem StandardizedLaw.outer_gapJ1_and_completed_square_bounds
    {P : ProbabilityMeasure ℝ} {ι_pos ι_neg : Type*} [Fintype ι_pos] [Fintype ι_neg]
    (hP : StandardizedLaw P) {A B R : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hgap : (P : Measure ℝ) (Set.Ioo (-A) B) = 0)
    (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    (G_pos : FiniteGapFamily P ι_pos) (hG_pos : ∀ i, B ≤ G_pos.u i ∧ G_pos.v i ≤ R)
    (G_neg : FiniteGapFamily P ι_neg) (hG_neg : ∀ j, -R ≤ G_neg.u j ∧ G_neg.v j ≤ -A) :
    let J1_o := gapJ1 G_pos + gapJ1 G_neg
    let J2_o := gapJ2 G_pos + gapJ2 G_neg
    let ρ := thirdAbsoluteMoment P
    (-R * centralTNeg P A / 2 ≤ J1_o ∧ J1_o ≤ R * centralTPos P B / 2) ∧
      (∀ d_o : ℝ, R ≤ 6 →
        (Real.sqrt 10 - 1) * centralTPos P B + (Real.sqrt 10 + 1) * centralTNeg P A ≤ d_o →
        -(75 / 104) * d_o ≤ J1_o ∧ J1_o ≤ (3 / 2) * d_o) ∧
      3 * (ρ * J1_o - J2_o) ≤
        (3 / 8) * ((max (ρ - B) 0) ^ 2 * centralTPos P B + (R - ρ) ^ 2 * centralTNeg P A) := by
  dsimp only
  obtain ⟨hR1, _⟩ := hP.one_le_and_thirdAbsoluteMoment_le_of_abs_le hR
  have hR0 : 0 ≤ R := by linarith
  obtain ⟨_, _, hid_Tp, hid_Tn⟩ := hP.outer_tail_moment_identities hA hB hgap
  obtain ⟨_, _, hTp_nn, hTn_nn, _, _, _, _, _⟩ :=
    hP.central_gap_moment_bounds hA hB (measure_Ioo_eq_zero_iff_ae_le_or_ge.mp hgap)
  -- Tonelli evaluations of `∫_{t > B} τ(t) (2 t) dt = T_+` and `∫_{t < -A} τ(t) (2 (-t)) dt = T_-`:
  have hftc_2t : ∀ c x : ℝ, (∫ t in c..x, 2 * t) = x ^ 2 - c ^ 2 := by
    intro c x
    have hd (y : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2) (2 * y) y := by
      convert (hasDerivAt_id' y).pow 2 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
      ((show Continuous (fun t : ℝ => 2 * t) by fun_prop).intervalIntegrable c x)]
  have hi_2t_pos : IntegrableOn (fun x : ℝ => x * ∫ t in B..x, 2 * t)
      (Set.Ici B) (P : Measure ℝ) := by
    have heq : (fun x : ℝ => x * ∫ t in B..x, 2 * t) =
        fun x : ℝ => x ^ 3 - B ^ 2 * x := by funext x; rw [hftc_2t]; ring
    rw [heq]; exact (hP.integrable_cube.sub (hP.integrable_id.const_mul (B ^ 2))).integrableOn
  obtain ⟨hp_2t_int, hp_2t_eq⟩ := hP.pos_tail_tonelli hB
    (show Continuous (fun t : ℝ => 2 * t) by fun_prop).continuousOn
    (fun t ht => by linarith) hi_2t_pos
  have hp_Tp : (∫ t in Set.Ioi B, zeroBiasDensity P t * (2 * t)) = centralTPos P B := by
    rw [hp_2t_eq]; simp_rw [hftc_2t]; exact hid_Tp
  have hi_2t_neg : IntegrableOn (fun x : ℝ => (-x) * ∫ u in A..(-x), 2 * u)
      (Set.Iic (-A)) (P : Measure ℝ) := by
    have heq : (fun x : ℝ => (-x) * ∫ u in A..(-x), 2 * u) =
        fun x : ℝ => -x ^ 3 + A ^ 2 * x := by funext x; rw [hftc_2t]; ring
    rw [heq]; exact (hP.integrable_cube.neg.add (hP.integrable_id.const_mul (A ^ 2))).integrableOn
  obtain ⟨hn_2t_int, hn_2t_eq⟩ := hP.neg_tail_tonelli hA
    (show Continuous (fun u : ℝ => 2 * u) by fun_prop).continuousOn
    (fun u hu => by linarith) hi_2t_neg
  have hn_Tn : (∫ t in Set.Iio (-A), zeroBiasDensity P t * (2 * (-t))) = centralTNeg P A := by
    rw [hn_2t_eq]; simp_rw [hftc_2t]; exact hid_Tn
  -- 1. `0 ≤ gapJ1 G_pos ≤ R * T_+ / 2` and `-R * T_- / 2 ≤ gapJ1 G_neg ≤ 0`:
  have hJ1_pos_nn : 0 ≤ gapJ1 G_pos := by
    unfold gapJ1
    refine Finset.sum_nonneg fun i _ => mul_nonneg (G_pos.tau_nonneg hP i) ?_
    refine intervalIntegral.integral_nonneg (G_pos.le i) fun t ht => ?_
    exact mul_nonneg (sub_nonneg.mpr ht.1) (hB.trans ((hG_pos i).1.trans ht.1))
  have hJ1_pos_le : gapJ1 G_pos ≤ R * centralTPos P B / 2 := by
    unfold gapJ1
    have hF : ∀ i : ι_pos, (∫ t in G_pos.u i..G_pos.v i, (t - G_pos.u i) * t) ≤
        ∫ t in G_pos.u i..G_pos.v i, (R / 2) * (2 * t) := by
      intro i
      refine intervalIntegral.integral_mono_on (G_pos.le i)
        ((show Continuous (fun t : ℝ => (t - G_pos.u i) * t) by fun_prop).intervalIntegrable _ _)
        ((show Continuous (fun t : ℝ => (R / 2) * (2 * t)) by fun_prop).intervalIntegrable _ _) ?_
      intro t ht
      have ht0 : 0 ≤ t := hB.trans ((hG_pos i).1.trans ht.1)
      have htu : t - G_pos.u i ≤ R := by linarith [hB, (hG_pos i).1, (hG_pos i).2, ht.2]
      calc (t - G_pos.u i) * t
          ≤ R * t := mul_le_mul_of_nonneg_right htu ht0
        _ = (R / 2) * (2 * t) := by ring
    have hint_pos : IntegrableOn (fun t : ℝ => zeroBiasDensity P t * ((R / 2) * (2 * t)))
        (Set.Ioi B) volume := by
      have heq : (fun t : ℝ => zeroBiasDensity P t * ((R / 2) * (2 * t))) =
          fun t : ℝ => (R / 2) * (zeroBiasDensity P t * (2 * t)) := by funext t; ring
      rw [heq]
      exact hp_2t_int.const_mul (R / 2)
    have hsum := G_pos.sum_tau_mul_le_setIntegral hP measurableSet_Ioi
      (fun i _ ht => lt_of_le_of_lt (hG_pos i).1 ht.1)
      (fun t ht => by have : B < t := ht; nlinarith) hint_pos hF
    have hrhs : (∫ t in Set.Ioi B, zeroBiasDensity P t * ((R / 2) * (2 * t))) =
        R * centralTPos P B / 2 := by
      have heq : (fun t : ℝ => zeroBiasDensity P t * ((R / 2) * (2 * t))) =
          fun t : ℝ => (R / 2) * (zeroBiasDensity P t * (2 * t)) := by funext t; ring
      rw [heq, integral_const_mul, hp_Tp]
      ring
    linarith
  have hJ1_neg_nonpos : gapJ1 G_neg ≤ 0 := by
    unfold gapJ1
    refine Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (G_neg.tau_nonneg hP j) ?_
    rw [← neg_nonneg, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg (G_neg.le j) fun t ht => ?_
    have ht_nonpos : t ≤ 0 := ht.2.trans ((hG_neg j).2.trans (by linarith))
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.1) ht_nonpos)
  have hJ1_neg_ge : -R * centralTNeg P A / 2 ≤ gapJ1 G_neg := by
    suffices hneg : -gapJ1 G_neg ≤ R * centralTNeg P A / 2 by linarith
    have hneg_eq : -gapJ1 G_neg =
        ∑ j : ι_neg, G_neg.tau j * ∫ t in G_neg.u j..G_neg.v j, -(t - G_neg.u j) * t := by
      unfold gapJ1
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : (∫ t in G_neg.u j..G_neg.v j, -(t - G_neg.u j) * t) =
          -(∫ t in G_neg.u j..G_neg.v j, (t - G_neg.u j) * t) := by
        have hcongr : (fun t : ℝ => -(t - G_neg.u j) * t) =
            fun t : ℝ => -((t - G_neg.u j) * t) := by funext t; ring
        rw [hcongr, intervalIntegral.integral_neg]
      rw [h1]
      ring
    rw [hneg_eq]
    have hF : ∀ j : ι_neg, (∫ t in G_neg.u j..G_neg.v j, -(t - G_neg.u j) * t) ≤
        ∫ t in G_neg.u j..G_neg.v j, (R / 2) * (2 * (-t)) := by
      intro j
      refine intervalIntegral.integral_mono_on (G_neg.le j)
        ((show Continuous (fun t : ℝ => -(t - G_neg.u j) * t) by fun_prop).intervalIntegrable _ _)
        ((show Continuous (fun t : ℝ => (R / 2) * (2 * (-t))) by fun_prop).intervalIntegrable _ _) ?_
      intro t ht
      have ht_nonpos : t ≤ 0 := ht.2.trans ((hG_neg j).2.trans (by linarith))
      have htu : t - G_neg.u j ≤ R := by linarith [(hG_neg j).1, ht_nonpos]
      calc -(t - G_neg.u j) * t
          = (t - G_neg.u j) * (-t) := by ring
        _ ≤ R * (-t) := mul_le_mul_of_nonneg_right htu (by linarith)
        _ = (R / 2) * (2 * (-t)) := by ring
    have hint_neg : IntegrableOn (fun t : ℝ => zeroBiasDensity P t * ((R / 2) * (2 * (-t))))
        (Set.Iio (-A)) volume := by
      have heq : (fun t : ℝ => zeroBiasDensity P t * ((R / 2) * (2 * (-t)))) =
          fun t : ℝ => (R / 2) * (zeroBiasDensity P t * (2 * (-t))) := by funext t; ring
      rw [heq]
      exact hn_2t_int.const_mul (R / 2)
    have hsum := G_neg.sum_tau_mul_le_setIntegral hP measurableSet_Iio
      (fun j _ ht => lt_of_lt_of_le ht.2 (hG_neg j).2)
      (fun t ht => by have : t < -A := ht; nlinarith) hint_neg hF
    have hrhs : (∫ t in Set.Iio (-A), zeroBiasDensity P t * ((R / 2) * (2 * (-t)))) =
        R * centralTNeg P A / 2 := by
      have heq : (fun t : ℝ => zeroBiasDensity P t * ((R / 2) * (2 * (-t)))) =
          fun t : ℝ => (R / 2) * (zeroBiasDensity P t * (2 * (-t))) := by funext t; ring
      rw [heq, integral_const_mul, hn_Tn]
      ring
    linarith
  have hJ1_bounds :
      -R * centralTNeg P A / 2 ≤ gapJ1 G_pos + gapJ1 G_neg ∧
        gapJ1 G_pos + gapJ1 G_neg ≤ R * centralTPos P B / 2 :=
    ⟨by linarith, by linarith⟩
  -- 2. Numerical `R ≤ 6` implication under outer defect budget `d_o`:
  have hnum : ∀ d_o : ℝ, R ≤ 6 →
      (Real.sqrt 10 - 1) * centralTPos P B + (Real.sqrt 10 + 1) * centralTNeg P A ≤ d_o →
      -(75 / 104) * d_o ≤ gapJ1 G_pos + gapJ1 G_neg ∧
        gapJ1 G_pos + gapJ1 G_neg ≤ (3 / 2) * d_o := by
    intro d_o hR6 hdo
    have hs10_sq : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
    have hs10_gt3 : (3 : ℝ) < Real.sqrt 10 :=
      lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg 10) (by rw [hs10_sq]; norm_num)
    have hs10_lb : (237 : ℝ) < 75 * Real.sqrt 10 :=
      lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (by norm_num) (Real.sqrt_nonneg 10))
        (by rw [mul_pow, hs10_sq]; norm_num)
    have h1 : 2 * centralTPos P B ≤ (Real.sqrt 10 - 1) * centralTPos P B :=
      mul_le_mul_of_nonneg_right (by linarith) hTp_nn
    have h2 : 312 * centralTNeg P A ≤ 75 * ((Real.sqrt 10 + 1) * centralTNeg P A) := by
      have hc : (312 : ℝ) ≤ 75 * (Real.sqrt 10 + 1) := by linarith
      exact (mul_le_mul_of_nonneg_right hc hTn_nn).trans_eq (by ring)
    have h3 : (0 : ℝ) ≤ (Real.sqrt 10 - 1) * centralTPos P B :=
      mul_nonneg (by linarith) hTp_nn
    have h4 : (0 : ℝ) ≤ (Real.sqrt 10 + 1) * centralTNeg P A :=
      mul_nonneg (by linarith) hTn_nn
    have hup : R * centralTPos P B / 2 ≤ 3 * centralTPos P B := by
      have hm := mul_le_mul_of_nonneg_right hR6 hTp_nn
      linarith
    have hlo : -3 * centralTNeg P A ≤ -R * centralTNeg P A / 2 := by
      have hm := mul_le_mul_of_nonneg_right hR6 hTn_nn
      linarith
    exact ⟨by linarith [hJ1_bounds.1], by linarith [hJ1_bounds.2]⟩
  -- 3. Completed-square outer bound on `3 * (ρ * J1_o - J2_o)`:
  set ρ := thirdAbsoluteMoment P
  set M_pos : ℝ := max (ρ - B) 0
  have hpos_cs : ρ * gapJ1 G_pos - gapJ2 G_pos ≤ (M_pos ^ 2 / 8) * centralTPos P B := by
    have hcomb : ρ * gapJ1 G_pos - gapJ2 G_pos =
        ∑ i : ι_pos, G_pos.tau i * ∫ t in G_pos.u i..G_pos.v i, (t - G_pos.u i) * t * (ρ - t) := by
      unfold gapJ1 gapJ2
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi1 : IntervalIntegrable (fun t : ℝ => ρ * ((t - G_pos.u i) * t)) volume
          (G_pos.u i) (G_pos.v i) :=
        ((show Continuous (fun t : ℝ => (t - G_pos.u i) * t) by fun_prop).const_mul ρ).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun t : ℝ => (t - G_pos.u i) * t * |t|) volume
          (G_pos.u i) (G_pos.v i) :=
        (show Continuous (fun t : ℝ => (t - G_pos.u i) * t * |t|) by fun_prop).intervalIntegrable _ _
      have hmul : ρ * (G_pos.tau i * ∫ t in G_pos.u i..G_pos.v i, (t - G_pos.u i) * t) -
          G_pos.tau i * (∫ t in G_pos.u i..G_pos.v i, (t - G_pos.u i) * t * |t|) =
          G_pos.tau i * ((∫ t in G_pos.u i..G_pos.v i, ρ * ((t - G_pos.u i) * t)) -
            ∫ t in G_pos.u i..G_pos.v i, (t - G_pos.u i) * t * |t|) := by
        rw [intervalIntegral.integral_const_mul]; ring
      rw [hmul, ← intervalIntegral.integral_sub hi1 hi2]
      congr 1
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (G_pos.le i)] at ht
      have ht0 : 0 ≤ t := hB.trans ((hG_pos i).1.trans ht.1)
      simp only [abs_of_nonneg ht0]
      ring
    rw [hcomb]
    have hF : ∀ i : ι_pos, (∫ t in G_pos.u i..G_pos.v i, (t - G_pos.u i) * t * (ρ - t)) ≤
        ∫ t in G_pos.u i..G_pos.v i, (M_pos ^ 2 / 8) * (2 * t) := by
      intro i
      refine intervalIntegral.integral_mono_on (G_pos.le i)
        ((show Continuous (fun t : ℝ => (t - G_pos.u i) * t * (ρ - t)) by fun_prop).intervalIntegrable _ _)
        ((show Continuous (fun t : ℝ => (M_pos ^ 2 / 8) * (2 * t)) by fun_prop).intervalIntegrable _ _) ?_
      intro t ht
      have ht0 : 0 ≤ t := hB.trans ((hG_pos i).1.trans ht.1)
      have htu0 : 0 ≤ t - G_pos.u i := sub_nonneg.mpr ht.1
      have hrhs0 : 0 ≤ (M_pos ^ 2 / 8) * (2 * t) :=
        mul_nonneg (div_nonneg (sq_nonneg M_pos) (by norm_num)) (by linarith)
      by_cases hρt : ρ ≤ t
      · have hle0 : (t - G_pos.u i) * t * (ρ - t) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg htu0 ht0) (by linarith)
        linarith
      · have htρ : t < ρ := not_le.mp hρt
        have hsum_le : ρ - G_pos.u i ≤ M_pos :=
          (sub_le_sub_left (hG_pos i).1 ρ).trans (le_max_left _ _)
        have hsum_nn : 0 ≤ ρ - G_pos.u i := by linarith [ht.1]
        have hamgm : 4 * (t - G_pos.u i) * (ρ - t) ≤ M_pos ^ 2 := by
          have h1 : 4 * (t - G_pos.u i) * (ρ - t) ≤ (ρ - G_pos.u i) ^ 2 := by
            have hid1 : (ρ - G_pos.u i) ^ 2 - 4 * (t - G_pos.u i) * (ρ - t) =
                (2 * t - ρ - G_pos.u i) ^ 2 := by ring
            linarith [sq_nonneg (2 * t - ρ - G_pos.u i)]
          have h2 : (ρ - G_pos.u i) ^ 2 ≤ M_pos ^ 2 :=
            pow_le_pow_left₀ hsum_nn hsum_le 2
          exact h1.trans h2
        have hmul_t := mul_le_mul_of_nonneg_right hamgm ht0
        linarith
    have hint_cs : IntegrableOn (fun t : ℝ => zeroBiasDensity P t * ((M_pos ^ 2 / 8) * (2 * t)))
        (Set.Ioi B) volume := by
      have heq : (fun t : ℝ => zeroBiasDensity P t * ((M_pos ^ 2 / 8) * (2 * t))) =
          fun t : ℝ => (M_pos ^ 2 / 8) * (zeroBiasDensity P t * (2 * t)) := by funext t; ring
      rw [heq]
      exact hp_2t_int.const_mul (M_pos ^ 2 / 8)
    have hsum := G_pos.sum_tau_mul_le_setIntegral hP measurableSet_Ioi
      (fun i _ ht => lt_of_le_of_lt (hG_pos i).1 ht.1)
      (fun t ht => by
        have : B < t := ht
        exact mul_nonneg (div_nonneg (sq_nonneg M_pos) (by norm_num)) (by linarith)) hint_cs hF
    have hrhs : (∫ t in Set.Ioi B, zeroBiasDensity P t * ((M_pos ^ 2 / 8) * (2 * t))) =
        (M_pos ^ 2 / 8) * centralTPos P B := by
      have heq : (fun t : ℝ => zeroBiasDensity P t * ((M_pos ^ 2 / 8) * (2 * t))) =
          fun t : ℝ => (M_pos ^ 2 / 8) * (zeroBiasDensity P t * (2 * t)) := by funext t; ring
      rw [heq, integral_const_mul, hp_Tp]
    linarith
  have hneg_cs : ρ * gapJ1 G_neg - gapJ2 G_neg ≤ ((R - ρ) ^ 2 / 8) * centralTNeg P A := by
    have hcomb : ρ * gapJ1 G_neg - gapJ2 G_neg =
        ∑ j : ι_neg, G_neg.tau j * ∫ t in G_neg.u j..G_neg.v j, (t - G_neg.u j) * (-t) * ((-t) - ρ) := by
      unfold gapJ1 gapJ2
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hi1 : IntervalIntegrable (fun t : ℝ => ρ * ((t - G_neg.u j) * t)) volume
          (G_neg.u j) (G_neg.v j) :=
        ((show Continuous (fun t : ℝ => (t - G_neg.u j) * t) by fun_prop).const_mul ρ).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun t : ℝ => (t - G_neg.u j) * t * |t|) volume
          (G_neg.u j) (G_neg.v j) :=
        (show Continuous (fun t : ℝ => (t - G_neg.u j) * t * |t|) by fun_prop).intervalIntegrable _ _
      have hmul : ρ * (G_neg.tau j * ∫ t in G_neg.u j..G_neg.v j, (t - G_neg.u j) * t) -
          G_neg.tau j * (∫ t in G_neg.u j..G_neg.v j, (t - G_neg.u j) * t * |t|) =
          G_neg.tau j * ((∫ t in G_neg.u j..G_neg.v j, ρ * ((t - G_neg.u j) * t)) -
            ∫ t in G_neg.u j..G_neg.v j, (t - G_neg.u j) * t * |t|) := by
        rw [intervalIntegral.integral_const_mul]; ring
      rw [hmul, ← intervalIntegral.integral_sub hi1 hi2]
      congr 1
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (G_neg.le j)] at ht
      have ht_nonpos : t ≤ 0 := ht.2.trans ((hG_neg j).2.trans (by linarith))
      simp only [abs_of_nonpos ht_nonpos]
      ring
    rw [hcomb]
    have hF : ∀ j : ι_neg, (∫ t in G_neg.u j..G_neg.v j, (t - G_neg.u j) * (-t) * ((-t) - ρ)) ≤
        ∫ t in G_neg.u j..G_neg.v j, ((R - ρ) ^ 2 / 8) * (2 * (-t)) := by
      intro j
      refine intervalIntegral.integral_mono_on (G_neg.le j)
        ((show Continuous (fun t : ℝ => (t - G_neg.u j) * (-t) * ((-t) - ρ)) by fun_prop).intervalIntegrable _ _)
        ((show Continuous (fun t : ℝ => ((R - ρ) ^ 2 / 8) * (2 * (-t))) by fun_prop).intervalIntegrable _ _) ?_
      intro t ht
      have ht_nonpos : t ≤ 0 := ht.2.trans ((hG_neg j).2.trans (by linarith))
      have hy0 : 0 ≤ -t := by linarith
      have htu0 : 0 ≤ t - G_neg.u j := sub_nonneg.mpr ht.1
      have hrhs0 : 0 ≤ ((R - ρ) ^ 2 / 8) * (2 * (-t)) :=
        mul_nonneg (div_nonneg (sq_nonneg (R - ρ)) (by norm_num)) (by linarith)
      by_cases hyρ : -t ≤ ρ
      · have hle0 : (t - G_neg.u j) * (-t) * ((-t) - ρ) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg htu0 hy0) (by linarith)
        linarith
      · have hρy : ρ < -t := not_le.mp hyρ
        have htuR : 4 * (t - G_neg.u j) ≤ 4 * (R - (-t)) := by linarith [(hG_neg j).1]
        have hamgm : 4 * (t - G_neg.u j) * ((-t) - ρ) ≤ (R - ρ) ^ 2 := by
          have h1 : 4 * (t - G_neg.u j) * ((-t) - ρ) ≤ 4 * (R - (-t)) * ((-t) - ρ) :=
            mul_le_mul_of_nonneg_right htuR (by linarith)
          have h2 : 4 * (R - (-t)) * ((-t) - ρ) ≤ (R - ρ) ^ 2 := by
            have hid2 : (R - ρ) ^ 2 - 4 * (R - (-t)) * ((-t) - ρ) =
                (R + ρ + 2 * t) ^ 2 := by ring
            linarith [sq_nonneg (R + ρ + 2 * t)]
          exact h1.trans h2
        have hmul_y := mul_le_mul_of_nonneg_right hamgm hy0
        linarith
    have hint_cs : IntegrableOn (fun t : ℝ => zeroBiasDensity P t * (((R - ρ) ^ 2 / 8) * (2 * (-t))))
        (Set.Iio (-A)) volume := by
      have heq : (fun t : ℝ => zeroBiasDensity P t * (((R - ρ) ^ 2 / 8) * (2 * (-t)))) =
          fun t : ℝ => ((R - ρ) ^ 2 / 8) * (zeroBiasDensity P t * (2 * (-t))) := by funext t; ring
      rw [heq]
      exact hn_2t_int.const_mul ((R - ρ) ^ 2 / 8)
    have hsum := G_neg.sum_tau_mul_le_setIntegral hP measurableSet_Iio
      (fun j _ ht => lt_of_lt_of_le ht.2 (hG_neg j).2)
      (fun t ht => by
        have : t < -A := ht
        exact mul_nonneg (div_nonneg (sq_nonneg (R - ρ)) (by norm_num)) (by linarith)) hint_cs hF
    have hrhs : (∫ t in Set.Iio (-A), zeroBiasDensity P t * (((R - ρ) ^ 2 / 8) * (2 * (-t)))) =
        ((R - ρ) ^ 2 / 8) * centralTNeg P A := by
      have heq : (fun t : ℝ => zeroBiasDensity P t * (((R - ρ) ^ 2 / 8) * (2 * (-t)))) =
          fun t : ℝ => ((R - ρ) ^ 2 / 8) * (zeroBiasDensity P t * (2 * (-t))) := by funext t; ring
      rw [heq, integral_const_mul, hn_Tn]
    linarith
  exact ⟨hJ1_bounds, hnum, by linarith⟩

/-! ## Central gap moments, cell endpoint bounds, `J_{1,c}`, and Lemma `j:local:entry201:central` -/

/-- Exact evaluation `∫_{-A}^B (t - (-A)) t dt = centralGapP1 A B` (`sections/acquisition.tex`, line 425). -/
theorem integral_centralGap_P1 (A B : ℝ) :
    (∫ t in (-A)..B, (t - (-A)) * t) = centralGapP1 A B := by
  have hd (y : ℝ) : HasDerivAt (fun t : ℝ => t ^ 3 / 3 + A * t ^ 2 / 2) ((y - (-A)) * y) y := by
    convert (((hasDerivAt_id' y).pow 3).div_const 3).add
      (((hasDerivAt_id' y).pow 2).const_mul A |>.div_const 2) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
    ((show Continuous (fun t : ℝ => (t - (-A)) * t) by fun_prop).intervalIntegrable _ _)]
  unfold centralGapP1
  ring

/-- Exact evaluation `∫_{-A}^B (t - (-A)) t |t| dt = centralGapP2 A B` for `0 ≤ A`, `0 ≤ B`
(`sections/acquisition.tex`, line 425). -/
theorem integral_centralGap_P2 {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (∫ t in (-A)..B, (t - (-A)) * t * |t|) = centralGapP2 A B := by
  have hcont : Continuous (fun t : ℝ => (t - (-A)) * t * |t|) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-A) 0) (hcont.intervalIntegrable 0 B)]
  have hneg_congr : EqOn (fun t : ℝ => (t - (-A)) * t * |t|)
      (fun t : ℝ => -t ^ 3 - A * t ^ 2) (Set.uIcc (-A) 0) := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    simp only [abs_of_nonpos ht.2]
    ring
  have hpos_congr : EqOn (fun t : ℝ => (t - (-A)) * t * |t|)
      (fun t : ℝ => t ^ 3 + A * t ^ 2) (Set.uIcc 0 B) := by
    intro t ht
    rw [Set.uIcc_of_le hB] at ht
    simp only [abs_of_nonneg ht.1]
    ring
  rw [intervalIntegral.integral_congr hneg_congr, intervalIntegral.integral_congr hpos_congr]
  have hd_neg (y : ℝ) : HasDerivAt (fun t : ℝ => -t ^ 4 / 4 - A * t ^ 3 / 3)
      (-y ^ 3 - A * y ^ 2) y := by
    convert (((hasDerivAt_id' y).pow 4).neg.div_const 4).sub
      (((hasDerivAt_id' y).pow 3).const_mul A |>.div_const 3) using 1
    ring
  have hd_pos (y : ℝ) : HasDerivAt (fun t : ℝ => t ^ 4 / 4 + A * t ^ 3 / 3)
      (y ^ 3 + A * y ^ 2) y := by
    convert (((hasDerivAt_id' y).pow 4).div_const 4).add
      (((hasDerivAt_id' y).pow 3).const_mul A |>.div_const 3) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd_neg y)
      ((show Continuous (fun t : ℝ => -t ^ 3 - A * t ^ 2) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd_pos y)
      ((show Continuous (fun t : ℝ => t ^ 3 + A * t ^ 2) by fun_prop).intervalIntegrable _ _)]
  unfold centralGapP2
  ring

/-- **Central-gap `J_{1,c}`, `J_{2,c}` and `ρ J_{1,c} - J_{2,c}` evaluations
(`sections/acquisition.tex`, lines 425–426):**
whenever `0 ≤ A`, `0 ≤ B`, and `P(Set.Ioo (-A) B) = 0`, `J_{1,c} = m P_1(A, B)`,
`J_{2,c} = m P_2(A, B)`, and `ρ J_{1,c} - J_{2,c} = m G(A, B; ρ)` (with no zero-atom restriction). -/
theorem central_gap_J1_J2_eq {P : ProbabilityMeasure ℝ}
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hgap : (P : Measure ℝ) (Set.Ioo (-A) B) = 0) (ρ : ℝ) :
    let J1_c := zeroBiasDensity P B * ∫ t in (-A)..B, (t - (-A)) * t
    let J2_c := zeroBiasDensity P B * ∫ t in (-A)..B, (t - (-A)) * t * |t|
    J1_c = halfAbsMean P * centralGapP1 A B ∧
      J2_c = halfAbsMean P * centralGapP2 A B ∧
      ρ * J1_c - J2_c = halfAbsMean P * centralGapG A B ρ := by
  dsimp only
  obtain ⟨hτ, _⟩ := zeroBiasDensity_eq_halfAbsMean_on_central_gap hA hB hgap
  rw [hτ, integral_centralGap_P1, integral_centralGap_P2 hA hB]
  refine ⟨rfl, rfl, ?_⟩
  unfold centralGapG
  ring

/-- **Universal positive-mass and half-absolute-mean bound (`sections/acquisition.tex`, line 444):**
for every `StandardizedLaw P`, with `p = (P : Measure ℝ).real (Set.Ioi 0)` and
`q = (P : Measure ℝ).real (Set.Iio 0)`:
`0 < p`, `0 < q`, `p + q ≤ 1`, `p < 1`, `halfAbsMean P ^ 2 ≤ p * (1 - p)`, and
`halfAbsMean P ≤ √(p * (1 - p))` (holding even when `P({0}) > 0`). -/
theorem StandardizedLaw.halfAbsMean_sq_le_pos_mul_one_sub {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    let p := (P : Measure ℝ).real (Set.Ioi 0)
    let q := (P : Measure ℝ).real (Set.Iio 0)
    0 < p ∧ 0 < q ∧ p + q ≤ 1 ∧ p < 1 ∧
      halfAbsMean P ^ 2 ≤ p * (1 - p) ∧
      halfAbsMean P ≤ Real.sqrt (p * (1 - p)) := by
  dsimp only
  set p := (P : Measure ℝ).real (Set.Ioi 0)
  set q := (P : Measure ℝ).real (Set.Iio 0)
  set m := halfAbsMean P
  obtain ⟨ha_pos, ha_neg⟩ := hP.pos_and_neg_secondMoment_pos
  have hp_nn : 0 ≤ p := measureReal_nonneg
  have hq_nn : 0 ≤ q := measureReal_nonneg
  have hp_pos : 0 < p := by
    by_contra hp0
    have hp_eq : p = 0 := le_antisymm (not_lt.mp hp0) hp_nn
    have hnull : (P : Measure ℝ) (Set.Ioi 0) = 0 :=
      (measureReal_eq_zero_iff (μ := (P : Measure ℝ)) (s := Set.Ioi 0)).mp hp_eq
    have ha0 : posSecondMoment P = 0 := by
      unfold posSecondMoment
      rw [Measure.restrict_eq_zero.mpr hnull, integral_zero_measure]
    linarith
  have hq_pos : 0 < q := by
    by_contra hq0
    have hq_eq : q = 0 := le_antisymm (not_lt.mp hq0) hq_nn
    have hnull : (P : Measure ℝ) (Set.Iio 0) = 0 :=
      (measureReal_eq_zero_iff (μ := (P : Measure ℝ)) (s := Set.Iio 0)).mp hq_eq
    have ha0 : negSecondMoment P = 0 := by
      unfold negSecondMoment
      rw [Measure.restrict_eq_zero.mpr hnull, integral_zero_measure]
    linarith
  have hpq_le : p + q ≤ 1 := by
    have hdisj : Disjoint (Set.Ioi (0 : ℝ)) (Set.Iio 0) :=
      Set.disjoint_left.mpr fun x hx1 hx2 => lt_asymm hx1 hx2
    have hunion : p + q = (P : Measure ℝ).real (Set.Ioi (0 : ℝ) ∪ Set.Iio 0) :=
      (measureReal_union hdisj measurableSet_Iio).symm
    rw [hunion]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq (by simp)
  have hp_lt1 : p < 1 := by linarith
  -- Quadratic nonnegativity on `X > 0`: `0 ≤ ∫_{x > 0} (p x - m)^2 dP = p^2 a_+ - p m^2`
  have hcs_pos : m ^ 2 ≤ p * posSecondMoment P := by
    have hnn : 0 ≤ ∫ x in Set.Ioi (0 : ℝ), (p * x - m) ^ 2 ∂(P : Measure ℝ) :=
      integral_nonneg fun _ => sq_nonneg _
    have hexp : (fun x : ℝ => (p * x - m) ^ 2) =
        fun x : ℝ => p ^ 2 * x ^ 2 + (-2 * p * m) * x + m ^ 2 * (1 : ℝ) := by funext x; ring
    rw [hexp, integral_lin3 hP.integrable_sq.restrict hP.integrable_id.restrict
      (integrable_const (1 : ℝ)).restrict, setIntegral_const, smul_eq_mul, mul_one] at hnn
    have hprod : 0 ≤ p * (p * posSecondMoment P - m ^ 2) := by
      unfold posSecondMoment m halfAbsMean p at *
      linarith
    have hsub : 0 ≤ p * posSecondMoment P - m ^ 2 :=
      nonneg_of_mul_nonneg_right hprod hp_pos
    linarith
  -- Quadratic nonnegativity on `X < 0`: `0 ≤ ∫_{x < 0} (q (-x) - m)^2 dP = q^2 a_- - q m^2`
  have hcs_neg : m ^ 2 ≤ q * negSecondMoment P := by
    have hi_neg : Integrable (fun x : ℝ => -x) ((P : Measure ℝ).restrict (Set.Iio 0)) :=
      hP.integrable_id.neg.restrict
    have hnn : 0 ≤ ∫ x in Set.Iio (0 : ℝ), (q * (-x) - m) ^ 2 ∂(P : Measure ℝ) :=
      integral_nonneg fun _ => sq_nonneg _
    have hexp : (fun x : ℝ => (q * (-x) - m) ^ 2) =
        fun x : ℝ => q ^ 2 * x ^ 2 + (-2 * q * m) * (-x) + m ^ 2 * (1 : ℝ) := by funext x; ring
    rw [hexp, integral_lin3 hP.integrable_sq.restrict hi_neg
      (integrable_const (1 : ℝ)).restrict, hP.integral_neg_Iio_eq_halfAbsMean,
      setIntegral_const, smul_eq_mul, mul_one] at hnn
    have hprod : 0 ≤ q * (q * negSecondMoment P - m ^ 2) := by
      unfold negSecondMoment m q at *
      linarith
    have hsub : 0 ≤ q * negSecondMoment P - m ^ 2 :=
      nonneg_of_mul_nonneg_right hprod hq_pos
    linarith
  have hm_sq : m ^ 2 ≤ p * (1 - p) := by
    have hdiv_p : m ^ 2 / p ≤ posSecondMoment P := (div_le_iff₀ hp_pos).mpr (by linarith)
    have hdiv_q : m ^ 2 / q ≤ negSecondMoment P := (div_le_iff₀ hq_pos).mpr (by linarith)
    have h1mp_pos : 0 < 1 - p := by linarith
    have hq_le_1mp : q ≤ 1 - p := by linarith
    have hdiv_1mp : m ^ 2 / (1 - p) ≤ m ^ 2 / q :=
      div_le_div_of_nonneg_left (sq_nonneg m) hq_pos hq_le_1mp
    have hsum1 : m ^ 2 / p + m ^ 2 / (1 - p) ≤ 1 := by
      have hsec := posSecondMoment_add_negSecondMoment hP
      linarith
    have hcomb : m ^ 2 / p + m ^ 2 / (1 - p) = m ^ 2 / (p * (1 - p)) := by
      field_simp [hp_pos.ne', h1mp_pos.ne']
      ring
    rw [hcomb] at hsum1
    exact (div_le_one (mul_pos hp_pos h1mp_pos)).mp hsum1
  have hm_sqrt : m ≤ Real.sqrt (p * (1 - p)) :=
    Real.le_sqrt_of_sq_le hm_sq
  exact ⟨hp_pos, hq_pos, hpq_le, hp_lt1, hm_sq, hm_sqrt⟩

/-- **Central-gap endpoint upper bounds (`sections/acquisition.tex`, line 444):**
when `0 ≤ A`, `0 ≤ B`, and `P(Set.Ioo (-A) B) = 0`, with `p = (P : Measure ℝ).real (Set.Ioi 0)`:
1. `B ≤ √((1 - p) / p)` unconditionally,
2. under `(P : Measure ℝ) {0} = 0 ∨ 0 < B`, `A ≤ √(p / (1 - p))`
   (note: when `B = 0` and `P({0}) > 0`, `0 ∉ Set.Ioo (-A) 0` allows `A > √(p / (1 - p))`),
3. if `p ∈ Set.Icc l u` with `0 < l` and `u < 1`, then `B ≤ √((1 - l) / l)` and
   (under `(P : Measure ℝ) {0} = 0 ∨ 0 < B`) `A ≤ √(u / (1 - u))`. -/
theorem StandardizedLaw.central_gap_endpoint_bounds {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hgap : (P : Measure ℝ) (Set.Ioo (-A) B) = 0) :
    let p := (P : Measure ℝ).real (Set.Ioi 0)
    B ≤ Real.sqrt ((1 - p) / p) ∧
      (((P : Measure ℝ) {0} = 0 ∨ 0 < B) → A ≤ Real.sqrt (p / (1 - p))) ∧
      (∀ l u : ℝ, 0 < l → u < 1 → p ∈ Set.Icc l u →
        B ≤ Real.sqrt ((1 - l) / l) ∧
          (((P : Measure ℝ) {0} = 0 ∨ 0 < B) → A ≤ Real.sqrt (u / (1 - u)))) := by
  dsimp only
  set p := (P : Measure ℝ).real (Set.Ioi 0)
  set q := (P : Measure ℝ).real (Set.Iio 0)
  set m := halfAbsMean P
  obtain ⟨hp_pos, _, _, hp_lt1, hm_sq, _⟩ := hP.halfAbsMean_sq_le_pos_mul_one_sub
  have h1mp_pos : 0 < 1 - p := by linarith
  -- Positive-side Markov bound `p * B ≤ m`:
  have hpB : p * B ≤ m := by
    have hae : ∀ᵐ x ∂((P : Measure ℝ).restrict (Set.Ioi 0)), B ≤ x := by
      rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards [measure_Ioo_eq_zero_iff_ae_le_or_ge.mp hgap] with x hx hx_pos
      have hx0 : 0 < x := hx_pos
      rcases hx with hle | hge
      · exfalso; linarith
      · exact hge
    have hint : (∫ _ in Set.Ioi (0 : ℝ), B ∂(P : Measure ℝ)) ≤
        ∫ x in Set.Ioi (0 : ℝ), x ∂(P : Measure ℝ) :=
      integral_mono_ae (integrable_const B).integrableOn hP.integrable_id.integrableOn hae
    rw [setIntegral_const, smul_eq_mul] at hint
    exact hint
  have hB_le : B ≤ Real.sqrt ((1 - p) / p) := by
    have hB_sq : B ^ 2 ≤ (1 - p) / p := by
      have hpB_sq : (p * B) ^ 2 ≤ m ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hp_pos.le hB) hpB 2
      have h1 : p ^ 2 * B ^ 2 ≤ p * (1 - p) := by nlinarith
      have h2 : p * B ^ 2 ≤ 1 - p :=
        le_of_mul_le_mul_left (by linarith : p * (p * B ^ 2) ≤ p * (1 - p)) hp_pos
      exact (le_div_iff₀ hp_pos).mpr (by linarith)
    exact Real.le_sqrt_of_sq_le hB_sq
  -- Negative-side Markov bound `(1 - p) * A ≤ m` under `P({0}) = 0 ∨ 0 < B`:
  have hA_le : ((P : Measure ℝ) {0} = 0 ∨ 0 < B) → A ≤ Real.sqrt (p / (1 - p)) := by
    intro hcond
    rcases eq_or_lt_of_le hA with rfl | hA_pos
    · exact Real.sqrt_nonneg _
    · have h0_null : (P : Measure ℝ) {0} = 0 := by
        rcases hcond with h0 | hB_pos
        · exact h0
        · refine measure_mono_null (fun x hx => ?_) hgap
          rw [Set.mem_singleton_iff.mp hx]
          exact ⟨by linarith, hB_pos⟩
      have hq_eq : q = 1 - p := by
        have hdisj1 : Disjoint (Set.Iio (0 : ℝ)) ({0} : Set ℝ) :=
          Set.disjoint_singleton_right.mpr (by simp)
        have hdisj2 : Disjoint (Set.Iio (0 : ℝ) ∪ {0}) (Set.Ioi 0) := by
          refine Set.disjoint_left.mpr fun x hx1 hx2 => ?_
          have hx2' : 0 < x := hx2
          rcases hx1 with hxlt | rfl
          · exact lt_asymm hxlt hx2'
          · exact lt_irrefl 0 hx2'
        have huniv : (Set.Iio (0 : ℝ) ∪ {0}) ∪ Set.Ioi 0 = Set.univ := by
          ext x
          simp only [Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff, Set.mem_Ioi, Set.mem_univ,
            iff_true]
          rcases lt_trichotomy x 0 with hlt | rfl | hgt
          · exact Or.inl (Or.inl hlt)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr hgt
        have hsum : (P : Measure ℝ).real ((Set.Iio (0 : ℝ) ∪ {0}) ∪ Set.Ioi 0) = 1 := by
          rw [huniv]; simp
        rw [measureReal_union hdisj2 measurableSet_Ioi,
          measureReal_union hdisj1 (measurableSet_singleton 0),
          show (P : Measure ℝ).real {0} = 0 by simp [measureReal_def, h0_null], add_zero] at hsum
        linarith
      have hqA : (1 - p) * A ≤ m := by
        rw [← hq_eq]
        have hae : ∀ᵐ x ∂((P : Measure ℝ).restrict (Set.Iio 0)), A ≤ -x := by
          rw [ae_restrict_iff' measurableSet_Iio]
          filter_upwards [measure_Ioo_eq_zero_iff_ae_le_or_ge.mp hgap] with x hx hx_neg
          have hx0 : x < 0 := hx_neg
          rcases hx with hle | hge
          · linarith
          · exfalso; linarith
        have hint : (∫ _ in Set.Iio (0 : ℝ), A ∂(P : Measure ℝ)) ≤
            ∫ x in Set.Iio (0 : ℝ), (-x) ∂(P : Measure ℝ) :=
          integral_mono_ae (integrable_const A).integrableOn hP.integrable_id.neg.integrableOn hae
        rw [setIntegral_const, smul_eq_mul, hP.integral_neg_Iio_eq_halfAbsMean] at hint
        exact hint
      have hA_sq : A ^ 2 ≤ p / (1 - p) := by
        have hqA_sq : ((1 - p) * A) ^ 2 ≤ m ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg h1mp_pos.le hA) hqA 2
        have h1 : (1 - p) ^ 2 * A ^ 2 ≤ p * (1 - p) := by nlinarith
        have h2 : (1 - p) * A ^ 2 ≤ p :=
          le_of_mul_le_mul_left (by linarith : (1 - p) * ((1 - p) * A ^ 2) ≤ (1 - p) * p) h1mp_pos
        exact (le_div_iff₀ h1mp_pos).mpr (by linarith)
      exact Real.le_sqrt_of_sq_le hA_sq
  refine ⟨hB_le, hA_le, fun l u hl hu hpu => ?_⟩
  have hB_lu : B ≤ Real.sqrt ((1 - l) / l) := by
    refine hB_le.trans (Real.sqrt_le_sqrt ?_)
    rw [div_le_div_iff₀ hp_pos hl]
    nlinarith [hpu.1]
  refine ⟨hB_lu, fun hcond => (hA_le hcond).trans (Real.sqrt_le_sqrt ?_)⟩
  have h1mu_pos : 0 < 1 - u := by linarith
  rw [div_le_div_iff₀ h1mp_pos h1mu_pos]
  nlinarith [hpu.2]

/-- **Central-gap `J_{1,c}` bound (`sections/acquisition.tex`, line 434):**
whenever `0 ≤ A`, `0 ≤ B`, `P(Set.Ioo (-A) B) = 0`, and `0 < l ≤ (P : Measure ℝ).real (Set.Ioi 0)`,
`J_{1,c} = m * P_1(A, B) ≤ max (1 / 3) ((2 - 3 * l) / (6 * l * (1 - l)))`
(with no zero-atom restriction). -/
theorem StandardizedLaw.central_gapJ1_le_max {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {A B l : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hgap : (P : Measure ℝ) (Set.Ioo (-A) B) = 0)
    (hl_pos : 0 < l) (hl_le : l ≤ (P : Measure ℝ).real (Set.Ioi 0)) :
    zeroBiasDensity P B * (∫ t in (-A)..B, (t - (-A)) * t) ≤
        max (1 / 3) ((2 - 3 * l) / (6 * l * (1 - l))) ∧
      halfAbsMean P * centralGapP1 A B ≤
        max (1 / 3) ((2 - 3 * l) / (6 * l * (1 - l))) := by
  obtain ⟨hJ1_eq, _, _⟩ := central_gap_J1_J2_eq hA hB hgap (thirdAbsoluteMoment P)
  suffices hmain : halfAbsMean P * centralGapP1 A B ≤
      max (1 / 3) ((2 - 3 * l) / (6 * l * (1 - l))) by
    exact ⟨hJ1_eq.trans_le hmain, hmain⟩
  set p := (P : Measure ℝ).real (Set.Ioi 0)
  set m := halfAbsMean P
  obtain ⟨hp_pos, _, _, hp_lt1, _, hm_le_s⟩ := hP.halfAbsMean_sq_le_pos_mul_one_sub
  have hm_nn : 0 ≤ m := halfAbsMean_nonneg P
  rcases eq_or_lt_of_le hB with rfl | hB_pos
  · -- Degenerate `B = 0`: `P_1(A, 0) = -A^3 / 6 ≤ 0 ≤ 1 / 3`.
    have hp1_nonpos : centralGapP1 A 0 ≤ 0 := by
      unfold centralGapP1
      have hA3 : 0 ≤ A ^ 3 := pow_nonneg hA 3
      linarith
    have hle0 : m * centralGapP1 A 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hm_nn hp1_nonpos
    exact hle0.trans ((by norm_num : (0 : ℝ) ≤ 1 / 3).trans (le_max_left _ _))
  · -- `0 < B`: both `B ≤ (1 - p) / s` and `A ≤ p / s` hold with `s = √(p (1 - p))`.
    set s : ℝ := Real.sqrt (p * (1 - p))
    have h1mp_pos : 0 < 1 - p := by linarith
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (mul_pos hp_pos h1mp_pos)
    have hs_sq : s ^ 2 = p * (1 - p) := Real.sq_sqrt (mul_pos hp_pos h1mp_pos).le
    obtain ⟨hB_end, hA_end, _⟩ := hP.central_gap_endpoint_bounds hA hB_pos.le hgap
    have hB_le_Bu : B ≤ (1 - p) / s := by
      have hsq_eq : Real.sqrt ((1 - p) / p) = (1 - p) / s := by
        have h1 : ((1 - p) / s) ^ 2 = (1 - p) / p := by
          rw [div_pow, hs_sq]
          field_simp [hp_pos.ne', h1mp_pos.ne']
        rw [← h1, Real.sqrt_sq (div_pos h1mp_pos hs_pos).le]
      exact hB_end.trans_eq hsq_eq
    have hA_le_Au : A ≤ p / s := by
      have hsq_eq : Real.sqrt (p / (1 - p)) = p / s := by
        have h1 : (p / s) ^ 2 = p / (1 - p) := by
          rw [div_pow, hs_sq]
          field_simp [hp_pos.ne', h1mp_pos.ne']
        rw [← h1, Real.sqrt_sq (div_pos hp_pos hs_pos).le]
      exact (hA_end (Or.inr hB_pos)).trans_eq hsq_eq
    set A_u : ℝ := p / s
    set B_u : ℝ := (1 - p) / s
    have hBu_nn : 0 ≤ B_u := (div_pos h1mp_pos hs_pos).le
    have hAu_nn : 0 ≤ A_u := (div_pos hp_pos hs_pos).le
    have hp1_clip := centralGapP1_le_clipped_max le_rfl le_rfl ⟨hA, hA_le_Au⟩ ⟨hB_pos.le, hB_le_Bu⟩
    rw [max_eq_left hBu_nn] at hp1_clip
    have hp1_clip_nn : 0 ≤ centralGapP1 (min B_u A_u) B_u := by
      have h00 : centralGapP1 0 0 ≤ centralGapP1 (min B_u A_u) B_u := by
        have h0 := centralGapP1_le_clipped_max le_rfl le_rfl
          (⟨le_rfl, hAu_nn⟩ : (0 : ℝ) ∈ Set.Icc 0 A_u)
          (⟨le_rfl, hBu_nn⟩ : (0 : ℝ) ∈ Set.Icc 0 B_u)
        rw [max_eq_left hBu_nn] at h0
        exact h0
      have hz : centralGapP1 0 0 = 0 := by unfold centralGapP1; ring
      linarith
    have hm_prod : m * centralGapP1 A B ≤ s * centralGapP1 (min B_u A_u) B_u :=
      (mul_le_mul_of_nonneg_left hp1_clip hm_nn).trans
        (mul_le_mul_of_nonneg_right hm_le_s hp1_clip_nn)
    by_cases hp_half : 1 / 2 ≤ p
    · have hBu_le_Au : B_u ≤ A_u :=
        div_le_div_of_nonneg_right (by linarith) hs_pos.le
      rw [min_eq_left hBu_le_Au] at hm_prod
      have hval : s * centralGapP1 B_u B_u = 2 * (1 - p) ^ 2 / (3 * p) := by
        dsimp [B_u]
        unfold centralGapP1
        have hcalc : s * (((1 - p) / s) ^ 3 / 3 +
            (1 - p) / s * ((1 - p) / s) ^ 2 / 2 -
            ((1 - p) / s) ^ 3 / 6) =
            2 * (1 - p) ^ 3 / (3 * s ^ 2) := by
          field_simp [hs_pos.ne']
          ring
        rw [hcalc, hs_sq]
        field_simp [hp_pos.ne', h1mp_pos.ne']
      have hle_third : 2 * (1 - p) ^ 2 / (3 * p) ≤ 1 / 3 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      exact (hm_prod.trans_eq hval).trans (hle_third.trans (le_max_left _ _))
    · have hp_lt_half : p < 1 / 2 := not_le.mp hp_half
      have hAu_le_Bu : A_u ≤ B_u :=
        div_le_div_of_nonneg_right (by linarith) hs_pos.le
      rw [min_eq_right hAu_le_Bu] at hm_prod
      have hval : s * centralGapP1 A_u B_u = (2 - 3 * p) / (6 * p * (1 - p)) := by
        dsimp [A_u, B_u]
        unfold centralGapP1
        have hcalc : s * (((1 - p) / s) ^ 3 / 3 +
            p / s * ((1 - p) / s) ^ 2 / 2 -
            (p / s) ^ 3 / 6) =
            (2 * (1 - p) ^ 3 + 3 * p * (1 - p) ^ 2 - p ^ 3) / (6 * s ^ 2) := by
          field_simp [hs_pos.ne']
          ring
        have hnum_id : 2 * (1 - p) ^ 3 + 3 * p * (1 - p) ^ 2 - p ^ 3 = 2 - 3 * p := by ring
        rw [hcalc, hnum_id, hs_sq]
        ring
      have h1ml_pos : 0 < 1 - l := by linarith
      have hmono_l : (2 - 3 * p) / (6 * p * (1 - p)) ≤ (2 - 3 * l) / (6 * l * (1 - l)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hid : (2 - 3 * l) * (6 * p * (1 - p)) - (2 - 3 * p) * (6 * l * (1 - l)) =
            6 * (p - l) * (2 * (1 - p) * (1 - l) + p * l) := by ring
        have hnn : 0 ≤ 6 * (p - l) * (2 * (1 - p) * (1 - l) + p * l) :=
          mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hl_le)) (by positivity)
        linarith
      exact (hm_prod.trans_eq hval).trans (hmono_l.trans (le_max_right _ _))

/-- **Cell-box extrema for central gap moments (`sections/acquisition.tex`, lines 431–435, `C51`–`C56`):**
on `[A_l, A_u] × [B_l, B_u]` (`0 ≤ A_l`, `0 ≤ B_l`) when `P(Set.Ioo (-A) B) = 0`:
1. `m * min (P_1(A_l, B_l)) (P_1(A_u, B_l)) ≤ J_{1,c} ≤ m * P_1(min(max(B_u, A_l), A_u), B_u)`,
2. `m * min (P_2(A_l, B_l)) (P_2(A_u, B_l)) ≤ J_{2,c}`,
3. `ρ * J_{1,c} - J_{2,c} ≤ m * G(A_u, ρ; ρ)` (where `r ↦ G(A_u, r; r)` is convex on `[0, ∞)` by
   `convexOn_centralGapG_at_r`). -/
theorem StandardizedLaw.central_gap_box_bounds {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {A_l A_u B_l B_u A B : ℝ}
    (hAl : 0 ≤ A_l) (hBl : 0 ≤ B_l)
    (hA : A ∈ Set.Icc A_l A_u) (hB : B ∈ Set.Icc B_l B_u)
    (hgap : (P : Measure ℝ) (Set.Ioo (-A) B) = 0) :
    let J1_c := zeroBiasDensity P B * ∫ t in (-A)..B, (t - (-A)) * t
    let J2_c := zeroBiasDensity P B * ∫ t in (-A)..B, (t - (-A)) * t * |t|
    let m := halfAbsMean P
    let ρ := thirdAbsoluteMoment P
    m * min (centralGapP1 A_l B_l) (centralGapP1 A_u B_l) ≤ J1_c ∧
      J1_c ≤ m * centralGapP1 (min (max B_u A_l) A_u) B_u ∧
      m * min (centralGapP2 A_l B_l) (centralGapP2 A_u B_l) ≤ J2_c ∧
      ρ * J1_c - J2_c ≤ m * centralGapG A_u ρ ρ := by
  dsimp only
  have hA0 : 0 ≤ A := hAl.trans hA.1
  have hB0 : 0 ≤ B := hBl.trans hB.1
  have hm0 : 0 ≤ halfAbsMean P := halfAbsMean_nonneg P
  have hρ0 : 0 ≤ thirdAbsoluteMoment P := by linarith [hP.one_le_thirdAbsoluteMoment]
  obtain ⟨hJ1, hJ2, hG⟩ := central_gap_J1_J2_eq hA0 hB0 hgap (thirdAbsoluteMoment P)
  rw [hG, hJ1, hJ2]
  exact ⟨mul_le_mul_of_nonneg_left (centralGapP1_ge_rect_min hAl hBl hA hB) hm0,
    mul_le_mul_of_nonneg_left (centralGapP1_le_clipped_max hAl hBl hA hB) hm0,
    mul_le_mul_of_nonneg_left (centralGapP2_ge_rect_min hAl hBl hA hB) hm0,
    mul_le_mul_of_nonneg_left (centralGapG_le_at_r hA0 hA.2 hB0 hρ0) hm0⟩

/-- **Measure-level Lemma `j:local:entry201:central` (`Complete central rectangle`,
`sections/acquisition.tex`, lines 442–454):**
for any probability measure `P` with a central gap `P(Set.Ioo (-A) B) = 0` (`0 ≤ A`, `0 ≤ B`),
if `A ∈ [A_l, A_u]`, `B ∈ [B_l, B_u]`, and `halfAbsMean P ∈ [m_l, m_u]`, then for every `ρ : ℝ`:
`ρ * J_{1,c} - J_{2,c} = halfAbsMean P * centralGapG A B ρ ≤ centralEnvelopeG A_l A_u B_l B_u m_l m_u ρ`,
where `ρ ↦ centralEnvelopeG A_l A_u B_l B_u m_l m_u ρ` is convex on `ℝ`
(`convexOn_centralEnvelopeG`). -/
theorem central_gap_charge_le_centralEnvelopeG {P : ProbabilityMeasure ℝ}
    {A_l A_u B_l B_u m_l m_u A B : ℝ}
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hgap : (P : Measure ℝ) (Set.Ioo (-A) B) = 0)
    (hA : A ∈ Set.Icc A_l A_u) (hB : B ∈ Set.Icc B_l B_u)
    (hm : halfAbsMean P ∈ Set.Icc m_l m_u) (ρ : ℝ) :
    let J1_c := zeroBiasDensity P B * ∫ t in (-A)..B, (t - (-A)) * t
    let J2_c := zeroBiasDensity P B * ∫ t in (-A)..B, (t - (-A)) * t * |t|
    ρ * J1_c - J2_c = halfAbsMean P * centralGapG A B ρ ∧
      ρ * J1_c - J2_c ≤ centralEnvelopeG A_l A_u B_l B_u m_l m_u ρ := by
  dsimp only
  obtain ⟨_, _, hG⟩ := central_gap_J1_J2_eq hA0 hB0 hgap ρ
  exact ⟨hG, hG.trans_le (centralGapG_mul_le_centralEnvelopeG hA hB hm ρ)⟩

/-- **Cell-parameterized Lemma `j:local:entry201:central` (`sections/acquisition.tex`, lines 443–449):**
for any `StandardizedLaw P` with `(P : Measure ℝ).real (Set.Ioi 0) ∈ [l, u]` (`0 < l`, `u < 1`),
`0 ≤ A_l ≤ A`, `0 ≤ B_l ≤ B`, `P(Set.Ioo (-A) B) = 0`, `(P : Measure ℝ) {0} = 0 ∨ 0 < B`, and
`halfAbsMean P ∈ [m_l, m_u]`, setting `A_u = √(u / (1 - u))` and `B_u = √((1 - l) / l)` yields
`thirdAbsoluteMoment P * J_{1,c} - J_{2,c} ≤ centralEnvelopeG A_l A_u B_l B_u m_l m_u (thirdAbsoluteMoment P)`. -/
theorem StandardizedLaw.central_gap_charge_le_cell_envelope {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {l u A_l B_l m_l m_u A B : ℝ}
    (hl : 0 < l) (hu : u < 1)
    (hp : (P : Measure ℝ).real (Set.Ioi 0) ∈ Set.Icc l u)
    (hAl : 0 ≤ A_l) (hBl : 0 ≤ B_l)
    (hA_lo : A_l ≤ A) (hB_lo : B_l ≤ B)
    (hgap : (P : Measure ℝ) (Set.Ioo (-A) B) = 0)
    (hcond : (P : Measure ℝ) {0} = 0 ∨ 0 < B)
    (hm : halfAbsMean P ∈ Set.Icc m_l m_u) :
    let A_u := Real.sqrt (u / (1 - u))
    let B_u := Real.sqrt ((1 - l) / l)
    let J1_c := zeroBiasDensity P B * ∫ t in (-A)..B, (t - (-A)) * t
    let J2_c := zeroBiasDensity P B * ∫ t in (-A)..B, (t - (-A)) * t * |t|
    let ρ := thirdAbsoluteMoment P
    ρ * J1_c - J2_c ≤ centralEnvelopeG A_l A_u B_l B_u m_l m_u ρ := by
  dsimp only
  have hA0 : 0 ≤ A := hAl.trans hA_lo
  have hB0 : 0 ≤ B := hBl.trans hB_lo
  obtain ⟨_, _, hlu⟩ := hP.central_gap_endpoint_bounds hA0 hB0 hgap
  obtain ⟨hB_hi, hA_hi⟩ := hlu l u hl hu hp
  exact (central_gap_charge_le_centralEnvelopeG hA0 hB0 hgap
    ⟨hA_lo, hA_hi hcond⟩ ⟨hB_lo, hB_hi⟩ hm (thirdAbsoluteMoment P)).2

end BerryEsseen


