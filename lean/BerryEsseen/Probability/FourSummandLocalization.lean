module

public import BerryEsseen.Analysis.BetaMomentCap
public import BerryEsseen.Analysis.GaussianSupportEnvelope
public import BerryEsseen.Certificates.FiniteBaseCerts
public import BerryEsseen.Probability.TwoThreeSupport

/-!
# Four-Summand Reference Law, Moment Excess, and Optimizer Localization

Formalizes Section `j:finite:n4-localization-section` (`main.tex`, lines 2316–2376):

1. **Three-point standardized reference law `Q` (`j:finite:n4-reference`):**
   `a = v_- / u`, `b = v_+ / u`, `w = 4 u^2 / (1 - β^2) ∈ (0, 1]`,
   `Q = (u / a) δ_{-a} + (1 - w) δ_0 + (u / b) δ_b`, with `StandardizedLaw Q` and
   `thirdAbsoluteMoment Q = (1 + β^2) / √(w (1 - β^2))`.
2. **Lemma `j:finite:n4-excess` (`main.tex`, lines 2325–2337):**
   Nonnegative integrand `W(x) = x_+ (x_+ - b)^2 + x_- (x_- - a)^2` with expectation
   `η = E[W(X)] = ρ(P) - r ≥ 0`, `η = 0 ↔ P = Q`, and physical third/fourth-moment
   decompositions (`j:finite:n4-physical-moments`).
3. **Refined four-summand Gaussian envelope and Proposition `j:finite:n4-localization`
   (`main.tex`, lines 2339–2376):**
   - Uniform bound `|predecessorGaussianTerm 4 H y| < (1 / 6) φ(0) |y|^3 + |y| / 5 + 1 / 15`
     for all `H, y : ℝ` (`abs_predecessorGaussianTerm_four_lt`).
   - Under `optimalConstant 3 ≤ finiteConstK3`, `(256 / 625 : ℝ) < optimalConstant 4`, and
     `thirdAbsoluteMoment P < 46 / 25` for any positive closed-CDF maximizing pair `(P, H)`
     at `n = 4`:
     `n4RefW P ∈ Ioc (625 / 2116) 1`, `|signedSecondMoment P| < 321 / 500`,
     `(P : Measure ℝ).support ⊆ Ioo (-101 / 25) (101 / 25)`, and hence
     `∀ᵐ x ∂P, |x| ≤ 17 / 4` and `|signedSecondMoment P| ≤ 13 / 20`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace BerryEsseen

/-! ## 1. Three-Point Reference Law `Q` (`j:finite:n4-reference`) -/

/-- Negative-side reference atom magnitude `a = v_- / u` (`main.tex`, line 2320). -/
def n4RefA (P : ProbabilityMeasure ℝ) : ℝ :=
  negSecondMoment P / halfAbsMean P

/-- Positive-side reference atom magnitude `b = v_+ / u` (`main.tex`, line 2320). -/
def n4RefB (P : ProbabilityMeasure ℝ) : ℝ :=
  posSecondMoment P / halfAbsMean P

/-- Nonzero-atom total weight `w = 4 u^2 / (1 - β^2)` (`main.tex`, line 2320). -/
def n4RefW (P : ProbabilityMeasure ℝ) : ℝ :=
  4 * halfAbsMean P ^ 2 / (1 - signedSecondMoment P ^ 2)

/-- Reference third absolute moment `r = (1 + β^2) / √(w (1 - β^2))` (`main.tex`, line 2323). -/
def n4RefR (P : ProbabilityMeasure ℝ) : ℝ :=
  (1 + signedSecondMoment P ^ 2) /
    Real.sqrt (n4RefW P * (1 - signedSecondMoment P ^ 2))

/-- Underlying Borel measure of the three-point reference law `Q` (`main.tex`, line 2321). -/
def n4ReferenceMeasure (P : ProbabilityMeasure ℝ) : Measure ℝ :=
  ENNReal.ofReal (halfAbsMean P / n4RefA P) • Measure.dirac (-n4RefA P) +
    ENNReal.ofReal (1 - n4RefW P) • Measure.dirac (0 : ℝ) +
    ENNReal.ofReal (halfAbsMean P / n4RefB P) • Measure.dirac (n4RefB P)

theorem StandardizedLaw.n4RefA_pos {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    0 < n4RefA P :=
  div_pos hP.pos_and_neg_secondMoment_pos.2 hP.halfAbsMean_pos

theorem StandardizedLaw.n4RefB_pos {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    0 < n4RefB P :=
  div_pos hP.pos_and_neg_secondMoment_pos.1 hP.halfAbsMean_pos

theorem StandardizedLaw.n4RefW_mem_Ioc {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    n4RefW P ∈ Ioc (0 : ℝ) 1 := by
  have hu : 0 < halfAbsMean P := hP.halfAbsMean_pos
  have hb : |signedSecondMoment P| < 1 := hP.abs_signedSecondMoment_lt_one
  have hden : 0 < 1 - signedSecondMoment P ^ 2 := by
    nlinarith [sq_abs (signedSecondMoment P), abs_nonneg (signedSecondMoment P)]
  unfold n4RefW
  exact ⟨div_pos (by positivity) hden, (div_le_one hden).mpr hP.four_mul_halfAbsMean_sq_le.1⟩

theorem StandardizedLaw.n4RefR_eq_div_two_mul_halfAbsMean {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    n4RefR P = (1 + signedSecondMoment P ^ 2) / (2 * halfAbsMean P) := by
  have hu : 0 < halfAbsMean P := hP.halfAbsMean_pos
  have hb : |signedSecondMoment P| < 1 := hP.abs_signedSecondMoment_lt_one
  have hden : 0 < 1 - signedSecondMoment P ^ 2 := by
    nlinarith [sq_abs (signedSecondMoment P), abs_nonneg (signedSecondMoment P)]
  unfold n4RefR n4RefW
  have hprod :
      4 * halfAbsMean P ^ 2 / (1 - signedSecondMoment P ^ 2) * (1 - signedSecondMoment P ^ 2) =
        (2 * halfAbsMean P) ^ 2 := by
    rw [div_mul_cancel₀ _ hden.ne']
    ring
  rw [hprod, Real.sqrt_sq (by positivity)]

theorem StandardizedLaw.n4Ref_weights_sum {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    halfAbsMean P / n4RefA P + halfAbsMean P / n4RefB P = n4RefW P := by
  have hu : halfAbsMean P ≠ 0 := hP.halfAbsMean_pos.ne'
  obtain ⟨hv_pos, hv_neg⟩ := hP.pos_and_neg_secondMoment_pos
  unfold n4RefA n4RefB n4RefW
  rw [posSecondMoment_eq hP, negSecondMoment_eq hP]
  have h1 : 1 + signedSecondMoment P ≠ 0 := by
    rw [posSecondMoment_eq hP] at hv_pos; linarith
  have h2 : 1 - signedSecondMoment P ≠ 0 := by
    rw [negSecondMoment_eq hP] at hv_neg; linarith
  have hden : 1 - signedSecondMoment P ^ 2 ≠ 0 := by
    have : 1 - signedSecondMoment P ^ 2 = (1 - signedSecondMoment P) * (1 + signedSecondMoment P) := by ring
    rw [this]
    exact mul_ne_zero h2 h1
  field_simp [hu, h1, h2, hden]
  ring

theorem StandardizedLaw.isProbabilityMeasure_n4ReferenceMeasure {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    IsProbabilityMeasure (n4ReferenceMeasure P) := by
  constructor
  unfold n4ReferenceMeasure
  simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    smul_eq_mul, mul_one]
  have hw1 : 0 ≤ halfAbsMean P / n4RefA P :=
    div_nonneg hP.halfAbsMean_pos.le hP.n4RefA_pos.le
  have hw2 : 0 ≤ 1 - n4RefW P := sub_nonneg.mpr hP.n4RefW_mem_Ioc.2
  have hw3 : 0 ≤ halfAbsMean P / n4RefB P :=
    div_nonneg hP.halfAbsMean_pos.le hP.n4RefB_pos.le
  rw [← ENNReal.ofReal_add hw1 hw2, ← ENNReal.ofReal_add (add_nonneg hw1 hw2) hw3]
  have hsum : halfAbsMean P / n4RefA P + (1 - n4RefW P) + halfAbsMean P / n4RefB P = 1 := by
    linarith [hP.n4Ref_weights_sum]
  rw [hsum, ENNReal.ofReal_one]

/-- The three-point standardized reference `ProbabilityMeasure ℝ` `Q` (`j:finite:n4-reference`). -/
def n4ReferenceLaw (P : ProbabilityMeasure ℝ) (hP : StandardizedLaw P) : ProbabilityMeasure ℝ :=
  ⟨n4ReferenceMeasure P, hP.isProbabilityMeasure_n4ReferenceMeasure⟩

private theorem integral_n4ReferenceMeasure {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (f : ℝ → ℝ) :
    (∫ x : ℝ, f x ∂n4ReferenceMeasure P) =
      (halfAbsMean P / n4RefA P) * f (-n4RefA P) +
        (1 - n4RefW P) * f 0 +
        (halfAbsMean P / n4RefB P) * f (n4RefB P) := by
  have hw1 : 0 ≤ halfAbsMean P / n4RefA P :=
    div_nonneg hP.halfAbsMean_pos.le hP.n4RefA_pos.le
  have hw2 : 0 ≤ 1 - n4RefW P := sub_nonneg.mpr hP.n4RefW_mem_Ioc.2
  have hw3 : 0 ≤ halfAbsMean P / n4RefB P :=
    div_nonneg hP.halfAbsMean_pos.le hP.n4RefB_pos.le
  have hi1 : Integrable f (ENNReal.ofReal (halfAbsMean P / n4RefA P) • Measure.dirac (-n4RefA P)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
  have hi2 : Integrable f (ENNReal.ofReal (1 - n4RefW P) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
  have hi3 : Integrable f (ENNReal.ofReal (halfAbsMean P / n4RefB P) • Measure.dirac (n4RefB P)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
  unfold n4ReferenceMeasure
  rw [integral_add_measure (hi1.add_measure hi2) hi3, integral_add_measure hi1 hi2]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul,
    ENNReal.toReal_ofReal hw1, ENNReal.toReal_ofReal hw2, ENNReal.toReal_ofReal hw3]

/-- `Q = n4ReferenceLaw P hP` is a standardized law with third absolute moment `n4RefR P`. -/
theorem n4ReferenceLaw_standardized_and_rho {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    StandardizedLaw (n4ReferenceLaw P hP) ∧
      thirdAbsoluteMoment (n4ReferenceLaw P hP) = n4RefR P := by
  have ha_pos : 0 < n4RefA P := hP.n4RefA_pos
  have hb_pos : 0 < n4RefB P := hP.n4RefB_pos
  have hu_pos : 0 < halfAbsMean P := hP.halfAbsMean_pos
  have hua : n4RefA P * halfAbsMean P = negSecondMoment P :=
    div_mul_cancel₀ _ hu_pos.ne'
  have hub : n4RefB P * halfAbsMean P = posSecondMoment P :=
    div_mul_cancel₀ _ hu_pos.ne'
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · -- `Integrable (fun x => |x| ^ 3) Q`
    change Integrable (fun x : ℝ => |x| ^ 3) (n4ReferenceMeasure P)
    unfold n4ReferenceMeasure
    have hi1 : Integrable (fun x : ℝ => |x| ^ 3)
        (ENNReal.ofReal (halfAbsMean P / n4RefA P) • Measure.dirac (-n4RefA P)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
    have hi2 : Integrable (fun x : ℝ => |x| ^ 3)
        (ENNReal.ofReal (1 - n4RefW P) • Measure.dirac (0 : ℝ)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
    have hi3 : Integrable (fun x : ℝ => |x| ^ 3)
        (ENNReal.ofReal (halfAbsMean P / n4RefB P) • Measure.dirac (n4RefB P)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
    exact (hi1.add_measure hi2).add_measure hi3
  · -- `mean_zero`
    change (∫ x : ℝ, x ∂n4ReferenceMeasure P) = 0
    rw [integral_n4ReferenceMeasure hP (fun x => x)]
    field_simp [ha_pos.ne', hb_pos.ne']
    ring
  · -- `second_moment_one`
    change (∫ x : ℝ, x ^ 2 ∂n4ReferenceMeasure P) = 1
    rw [integral_n4ReferenceMeasure hP (fun x => x ^ 2)]
    have h1 : halfAbsMean P / n4RefA P * (-n4RefA P) ^ 2 = negSecondMoment P := by
      calc
        halfAbsMean P / n4RefA P * (-n4RefA P) ^ 2 = n4RefA P * halfAbsMean P := by
          field_simp [ha_pos.ne']
        _ = negSecondMoment P := hua
    have h2 : halfAbsMean P / n4RefB P * n4RefB P ^ 2 = posSecondMoment P := by
      calc
        halfAbsMean P / n4RefB P * n4RefB P ^ 2 = n4RefB P * halfAbsMean P := by
          field_simp [hb_pos.ne']
        _ = posSecondMoment P := hub
    rw [h1, h2]
    linarith [posSecondMoment_add_negSecondMoment hP]
  · -- `thirdAbsoluteMoment Q = n4RefR P`
    unfold thirdAbsoluteMoment
    change (∫ x : ℝ, |x| ^ 3 ∂n4ReferenceMeasure P) = n4RefR P
    rw [integral_n4ReferenceMeasure hP (fun x => |x| ^ 3),
      abs_neg, abs_of_pos ha_pos, abs_of_pos hb_pos, abs_zero,
      hP.n4RefR_eq_div_two_mul_halfAbsMean]
    unfold n4RefA n4RefB
    rw [posSecondMoment_eq hP, negSecondMoment_eq hP]
    have hv1 : 1 + signedSecondMoment P ≠ 0 := by
      have := hP.pos_and_neg_secondMoment_pos.1
      rw [posSecondMoment_eq hP] at this; linarith
    have hv2 : 1 - signedSecondMoment P ≠ 0 := by
      have := hP.pos_and_neg_secondMoment_pos.2
      rw [negSecondMoment_eq hP] at this; linarith
    field_simp [hu_pos.ne', hv1, hv2]
    ring

/-! ## 2. Lemma `j:finite:n4-excess` (`main.tex`, lines 2325–2337) -/

/-- The nonnegative excess integrand `W(x) = x_+ (x_+ - b)^2 + x_- (x_- - a)^2`
(`main.tex`, line 2326). -/
def n4ExcessIntegrand (P : ProbabilityMeasure ℝ) (x : ℝ) : ℝ :=
  max x 0 * (max x 0 - n4RefB P) ^ 2 + max (-x) 0 * (max (-x) 0 - n4RefA P) ^ 2

/-- Half-line reference scale `c(x) = b` for `x > 0`, `a` for `x < 0`, `0` at `0`
(`main.tex`, line 2327). -/
def n4ScaleC (P : ProbabilityMeasure ℝ) (x : ℝ) : ℝ :=
  if 0 < x then n4RefB P else if x < 0 then n4RefA P else 0

/-- Real sign function `sgn(x) ∈ {-1, 0, 1}` (`main.tex`, line 2330). -/
def realSign (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

theorem n4ExcessIntegrand_nonneg (P : ProbabilityMeasure ℝ) (x : ℝ) :
    0 ≤ n4ExcessIntegrand P x := by
  unfold n4ExcessIntegrand
  exact add_nonneg (mul_nonneg (le_max_right x 0) (sq_nonneg _))
    (mul_nonneg (le_max_right (-x) 0) (sq_nonneg _))

private theorem n4ExcessIntegrand_eq_piecewise (P : ProbabilityMeasure ℝ) (x : ℝ) :
    n4ExcessIntegrand P x =
      |x| ^ 3 - 2 * n4RefB P * max x 0 ^ 2 + n4RefB P ^ 2 * max x 0 -
        2 * n4RefA P * max (-x) 0 ^ 2 + n4RefA P ^ 2 * max (-x) 0 := by
  unfold n4ExcessIntegrand
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h1 : max x 0 = 0 := max_eq_right hx.le
    have h2 : max (-x) 0 = -x := max_eq_left (neg_nonneg.mpr hx.le)
    rw [h1, h2, abs_of_neg hx]
    ring
  · simp
  · have h1 : max x 0 = x := max_eq_left hx.le
    have h2 : max (-x) 0 = 0 := max_eq_right (neg_nonpos.mpr hx.le)
    rw [h1, h2, abs_of_pos hx]
    ring

private theorem integrable_max_pos {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    Integrable (fun x : ℝ => max x 0) (P : Measure ℝ) :=
  hP.integrable_id.sup (integrable_const 0)

private theorem integrable_max_neg {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    Integrable (fun x : ℝ => max (-x) 0) (P : Measure ℝ) :=
  hP.integrable_id.neg.sup (integrable_const 0)

private theorem integrable_max_sq_pos {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    Integrable (fun x : ℝ => max x 0 ^ 2) (P : Measure ℝ) := by
  refine hP.integrable_sq.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx]
  · rw [max_eq_right (le_of_not_ge hx), zero_pow (by decide)]
    exact sq_nonneg x

private theorem integrable_max_sq_neg {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    Integrable (fun x : ℝ => max (-x) 0 ^ 2) (P : Measure ℝ) := by
  refine hP.integrable_sq.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  by_cases hx : x ≤ 0
  · rw [max_eq_left (neg_nonneg.mpr hx)]; ring_nf; exact le_rfl
  · rw [max_eq_right (neg_nonpos.mpr (le_of_not_ge hx)), zero_pow (by decide)]
    exact sq_nonneg x

private theorem integral_lin5' {μ : Measure ℝ}
    {f₁ f₂ f₃ f₄ f₅ : ℝ → ℝ}
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ)
    (h₄ : Integrable f₄ μ) (h₅ : Integrable f₅ μ)
    (c₁ c₂ c₃ c₄ c₅ : ℝ) :
    (∫ x : ℝ, (c₁ * f₁ x + c₂ * f₂ x + c₃ * f₃ x + c₄ * f₄ x + c₅ * f₅ x) ∂μ) =
      c₁ * (∫ x : ℝ, f₁ x ∂μ) + c₂ * (∫ x : ℝ, f₂ x ∂μ) + c₃ * (∫ x : ℝ, f₃ x ∂μ) +
        c₄ * (∫ x : ℝ, f₄ x ∂μ) + c₅ * (∫ x : ℝ, f₅ x ∂μ) := by
  have h12 : Integrable (fun x => c₁ * f₁ x + c₂ * f₂ x) μ :=
    (h₁.const_mul c₁).add (h₂.const_mul c₂)
  have h123 : Integrable (fun x => c₁ * f₁ x + c₂ * f₂ x + c₃ * f₃ x) μ :=
    h12.add (h₃.const_mul c₃)
  have h1234 : Integrable (fun x => c₁ * f₁ x + c₂ * f₂ x + c₃ * f₃ x + c₄ * f₄ x) μ :=
    h123.add (h₄.const_mul c₄)
  rw [integral_add h1234 (h₅.const_mul c₅), integral_add h123 (h₄.const_mul c₄),
    integral_add h12 (h₃.const_mul c₃), integral_add (h₁.const_mul c₁) (h₂.const_mul c₂),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul]

theorem StandardizedLaw.integrable_n4ExcessIntegrand {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    Integrable (n4ExcessIntegrand P) (P : Measure ℝ) := by
  have heq : n4ExcessIntegrand P =
      fun x : ℝ =>
        (|x| ^ 3 - 2 * n4RefB P * max x 0 ^ 2 + n4RefB P ^ 2 * max x 0) -
          2 * n4RefA P * max (-x) 0 ^ 2 + n4RefA P ^ 2 * max (-x) 0 := by
    funext x
    exact n4ExcessIntegrand_eq_piecewise P x
  rw [heq]
  exact (((hP.integrable_abs_cube.sub ((integrable_max_sq_pos hP).const_mul _)).add
    ((integrable_max_pos hP).const_mul _)).sub
    ((integrable_max_sq_neg hP).const_mul _)).add ((integrable_max_neg hP).const_mul _)

private theorem integral_max_neg_eq_halfAbsMean {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    (∫ x : ℝ, max (-x) 0 ∂(P : Measure ℝ)) = halfAbsMean P := by
  rw [← hP.integral_neg_Iio_eq_halfAbsMean, ← integral_indicator measurableSet_Iio]
  congr 1
  funext x
  by_cases hx : x < 0
  · have hxi : x ∈ Iio (0 : ℝ) := hx
    rw [Set.indicator_of_mem hxi, max_eq_left (neg_nonneg.mpr hx.le)]
  · have hxni : x ∉ Iio (0 : ℝ) := hx
    rw [Set.indicator_of_notMem hxni, max_eq_right (neg_nonpos.mpr (not_lt.mp hx))]

private theorem integral_max_sq_pos_eq {P : ProbabilityMeasure ℝ} :
    (∫ x : ℝ, max x 0 ^ 2 ∂(P : Measure ℝ)) = posSecondMoment P := by
  unfold posSecondMoment
  rw [← integral_indicator measurableSet_Ioi]
  congr 1
  funext x
  by_cases hx : 0 < x
  · have hxi : x ∈ Ioi (0 : ℝ) := hx
    rw [Set.indicator_of_mem hxi, max_eq_left hx.le]
  · have hxni : x ∉ Ioi (0 : ℝ) := hx
    rw [Set.indicator_of_notMem hxni, max_eq_right (not_lt.mp hx), zero_pow (by decide)]

private theorem integral_max_sq_neg_eq {P : ProbabilityMeasure ℝ} :
    (∫ x : ℝ, max (-x) 0 ^ 2 ∂(P : Measure ℝ)) = negSecondMoment P := by
  unfold negSecondMoment
  rw [← integral_indicator measurableSet_Iio]
  congr 1
  funext x
  by_cases hx : x < 0
  · have hxi : x ∈ Iio (0 : ℝ) := hx
    rw [Set.indicator_of_mem hxi, max_eq_left (neg_nonneg.mpr hx.le)]
    ring
  · have hxni : x ∉ Iio (0 : ℝ) := hx
    rw [Set.indicator_of_notMem hxni, max_eq_right (neg_nonpos.mpr (not_lt.mp hx)),
      zero_pow (by decide)]

/-- **Lemma `j:finite:n4-excess`, expectation identity and positivity (`main.tex`, lines 2326–2327):**
`∫ W(X) dP = thirdAbsoluteMoment P - n4RefR P ≥ 0`. -/
theorem integral_n4ExcessIntegrand_eq {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    (∫ x : ℝ, n4ExcessIntegrand P x ∂(P : Measure ℝ)) = thirdAbsoluteMoment P - n4RefR P ∧
      n4RefR P ≤ thirdAbsoluteMoment P := by
  have hu_pos : 0 < halfAbsMean P := hP.halfAbsMean_pos
  have hid :
      (∫ x : ℝ, n4ExcessIntegrand P x ∂(P : Measure ℝ)) =
        thirdAbsoluteMoment P - 2 * n4RefB P * posSecondMoment P +
          n4RefB P ^ 2 * halfAbsMean P - 2 * n4RefA P * negSecondMoment P +
          n4RefA P ^ 2 * halfAbsMean P := by
    have hfun : (fun x : ℝ => n4ExcessIntegrand P x) =
        fun x : ℝ =>
          1 * |x| ^ 3 + (-2 * n4RefB P) * max x 0 ^ 2 + n4RefB P ^ 2 * max x 0 +
            (-2 * n4RefA P) * max (-x) 0 ^ 2 + n4RefA P ^ 2 * max (-x) 0 := by
      funext x; rw [n4ExcessIntegrand_eq_piecewise]; ring
    rw [hfun,
      integral_lin5' hP.integrable_abs_cube (integrable_max_sq_pos hP)
        (integrable_max_pos hP) (integrable_max_sq_neg hP) (integrable_max_neg hP),
      ← halfAbsMean_eq_integral_max P, integral_max_neg_eq_halfAbsMean hP,
      integral_max_sq_pos_eq, integral_max_sq_neg_eq]
    unfold thirdAbsoluteMoment
    ring
  have eq_rhs :
      thirdAbsoluteMoment P - 2 * n4RefB P * posSecondMoment P +
          n4RefB P ^ 2 * halfAbsMean P - 2 * n4RefA P * negSecondMoment P +
          n4RefA P ^ 2 * halfAbsMean P =
        thirdAbsoluteMoment P - n4RefR P := by
    rw [hP.n4RefR_eq_div_two_mul_halfAbsMean]
    unfold n4RefA n4RefB
    rw [posSecondMoment_eq hP, negSecondMoment_eq hP]
    field_simp [hu_pos.ne']
    ring
  rw [eq_rhs] at hid
  have hnn : 0 ≤ ∫ x : ℝ, n4ExcessIntegrand P x ∂(P : Measure ℝ) :=
    integral_nonneg (n4ExcessIntegrand_nonneg P)
  exact ⟨hid, by linarith⟩

private theorem n4ExcessIntegrand_eq_zero_iff {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (x : ℝ) :
    n4ExcessIntegrand P x = 0 ↔ x = -n4RefA P ∨ x = 0 ∨ x = n4RefB P := by
  have ha : 0 < n4RefA P := hP.n4RefA_pos
  have hb : 0 < n4RefB P := hP.n4RefB_pos
  unfold n4ExcessIntegrand
  constructor
  · intro h0
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have h1 : max x 0 = 0 := max_eq_right hx.le
      have h2 : max (-x) 0 = -x := max_eq_left (neg_nonneg.mpr hx.le)
      rw [h1, h2] at h0
      have hnx_pos : 0 < -x := neg_pos.mpr hx
      have hsq0 : (-x - n4RefA P) ^ 2 = 0 := by nlinarith
      have hlin : -x - n4RefA P = 0 := sq_eq_zero_iff.mp hsq0
      exact Or.inl (by linarith)
    · exact Or.inr (Or.inl rfl)
    · have h1 : max x 0 = x := max_eq_left hx.le
      have h2 : max (-x) 0 = 0 := max_eq_right (neg_nonpos.mpr hx.le)
      rw [h1, h2] at h0
      have hsq0 : (x - n4RefB P) ^ 2 = 0 := by nlinarith
      have hlin : x - n4RefB P = 0 := sq_eq_zero_iff.mp hsq0
      exact Or.inr (Or.inr (by linarith))
  · rintro (rfl | rfl | rfl)
    · rw [max_eq_right (by linarith : -n4RefA P ≤ 0), neg_neg, max_eq_left ha.le]
      ring
    · simp
    · rw [max_eq_left hb.le, max_eq_right (by linarith : -n4RefB P ≤ 0)]
      ring

/-- **Lemma `j:finite:n4-excess`, equality characterization (`main.tex`, line 2327):**
`∫ W(X) dP = 0 ↔ P = Q` (`n4ReferenceLaw P hP`). -/
theorem integral_n4ExcessIntegrand_eq_zero_iff {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    (∫ x : ℝ, n4ExcessIntegrand P x ∂(P : Measure ℝ)) = 0 ↔ P = n4ReferenceLaw P hP := by
  have ha_pos : 0 < n4RefA P := hP.n4RefA_pos
  have hb_pos : 0 < n4RefB P := hP.n4RefB_pos
  constructor
  · intro hint0
    have hae0 : n4ExcessIntegrand P =ᵐ[(P : Measure ℝ)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall (n4ExcessIntegrand_nonneg P))
        hP.integrable_n4ExcessIntegrand).mp hint0
    let S : Set ℝ := {-n4RefA P, 0, n4RefB P}
    have hSc_null : (P : Measure ℝ) Sᶜ = 0 := by
      have hsub : Sᶜ ⊆ {x : ℝ | n4ExcessIntegrand P x ≠ 0} := by
        intro x hx hW0
        apply hx
        simpa [S] using (n4ExcessIntegrand_eq_zero_iff hP x).mp hW0
      exact measure_mono_null hsub (ae_iff.mp hae0)
    -- Decompose `(P : Measure ℝ)` onto the three disjoint singletons `{-a}`, `{0}`, `{b}`.
    set ca : ℝ≥0∞ := (P : Measure ℝ) {-n4RefA P}
    set c0 : ℝ≥0∞ := (P : Measure ℝ) {0}
    set cb : ℝ≥0∞ := (P : Measure ℝ) {n4RefB P}
    have hP_decomp :
        (P : Measure ℝ) =
          ca • Measure.dirac (-n4RefA P) + c0 • Measure.dirac (0 : ℝ) +
            cb • Measure.dirac (n4RefB P) := by
      ext E hE
      have hS_meas : MeasurableSet S := by
        dsimp [S]
        exact (((Set.finite_singleton (n4RefB P)).insert 0).insert (-n4RefA P)).measurableSet
      have hE_split : (P : Measure ℝ) E = (P : Measure ℝ) (E ∩ S) := by
        have hunion : E = (E ∩ S) ∪ (E ∩ Sᶜ) := by
          ext x
          simp only [mem_union, mem_inter_iff, mem_compl_iff]
          tauto
        have hdisj : Disjoint (E ∩ S) (E ∩ Sᶜ) :=
          Disjoint.mono inter_subset_right inter_subset_right disjoint_compl_right
        calc
          (P : Measure ℝ) E = (P : Measure ℝ) ((E ∩ S) ∪ (E ∩ Sᶜ)) := by rw [← hunion]
          _ = (P : Measure ℝ) (E ∩ S) + (P : Measure ℝ) (E ∩ Sᶜ) :=
            measure_union hdisj (hE.inter hS_meas.compl)
          _ = (P : Measure ℝ) (E ∩ S) := by
            rw [measure_mono_null inter_subset_right hSc_null, add_zero]
      have hES_eq : E ∩ S = (E ∩ {-n4RefA P}) ∪ (E ∩ {0}) ∪ (E ∩ {n4RefB P}) := by
        ext x
        simp only [S, mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_union]
        tauto
      have hd12 : Disjoint (E ∩ {-n4RefA P}) (E ∩ {0}) := by
        refine Set.disjoint_left.mpr fun x hx1 hx2 => ?_
        have h1 : x = -n4RefA P := hx1.2
        have h2 : x = 0 := hx2.2
        linarith
      have hd123 : Disjoint ((E ∩ {-n4RefA P}) ∪ (E ∩ {0})) (E ∩ {n4RefB P}) := by
        refine Set.disjoint_left.mpr fun x hx12 hx3 => ?_
        have h3 : x = n4RefB P := hx3.2
        rcases hx12 with hx1 | hx2
        · have h1 : x = -n4RefA P := hx1.2; linarith
        · have h2 : x = 0 := hx2.2; linarith
      have hsingle (p : ℝ) :
          (P : Measure ℝ) (E ∩ {p}) = (P : Measure ℝ) {p} * Measure.dirac p E := by
        by_cases hp : p ∈ E
        · have heq : E ∩ {p} = {p} := by ext x; simp [hp]
          rw [heq, Measure.dirac_apply' p hE, Set.indicator_of_mem hp, Pi.one_apply, mul_one]
        · have heq : E ∩ {p} = ∅ := by ext x; simp [hp]
          rw [heq, measure_empty, Measure.dirac_apply' p hE, Set.indicator_of_notMem hp,
            mul_zero]
      rw [hE_split, hES_eq,
        measure_union hd123 (hE.inter (measurableSet_singleton _)),
        measure_union hd12 (hE.inter (measurableSet_singleton _)),
        hsingle (-n4RefA P), hsingle 0, hsingle (n4RefB P)]
      simp [ca, c0, cb, Measure.coe_add, Measure.coe_smul]
    -- Identify `ca`, `cb`, `c0` by integrating `max x 0`, `max (-x) 0`, and `1`.
    have hca_fin : ca ≠ ⊤ := measure_ne_top (P : Measure ℝ) _
    have hc0_fin : c0 ≠ ⊤ := measure_ne_top (P : Measure ℝ) _
    have hcb_fin : cb ≠ ⊤ := measure_ne_top (P : Measure ℝ) _
    have hint_atomic (f : ℝ → ℝ) :
        (∫ x : ℝ, f x ∂(P : Measure ℝ)) =
          ca.toReal * f (-n4RefA P) + c0.toReal * f 0 + cb.toReal * f (n4RefB P) := by
      rw [hP_decomp]
      have hi1 : Integrable f (ca • Measure.dirac (-n4RefA P)) :=
        (integrable_dirac (by simp)).smul_measure hca_fin
      have hi2 : Integrable f (c0 • Measure.dirac (0 : ℝ)) :=
        (integrable_dirac (by simp)).smul_measure hc0_fin
      have hi3 : Integrable f (cb • Measure.dirac (n4RefB P)) :=
        (integrable_dirac (by simp)).smul_measure hcb_fin
      rw [integral_add_measure (hi1.add_measure hi2) hi3, integral_add_measure hi1 hi2]
      simp [integral_smul_measure, smul_eq_mul]
    have hcb_val : cb.toReal = halfAbsMean P / n4RefB P := by
      have h1 := (halfAbsMean_eq_integral_max P).trans (hint_atomic (fun x => max x 0))
      rw [max_eq_right (by linarith : -n4RefA P ≤ 0), max_self, max_eq_left hb_pos.le] at h1
      have h2 : cb.toReal * n4RefB P = halfAbsMean P := by linarith
      exact (eq_div_iff hb_pos.ne').mpr h2
    have hca_val : ca.toReal = halfAbsMean P / n4RefA P := by
      have h1 := (integral_max_neg_eq_halfAbsMean hP).symm.trans
        (hint_atomic (fun x => max (-x) 0))
      rw [neg_neg, max_eq_left ha_pos.le, neg_zero, max_self,
        max_eq_right (by linarith : -n4RefB P ≤ 0)] at h1
      have h2 : ca.toReal * n4RefA P = halfAbsMean P := by linarith
      exact (eq_div_iff ha_pos.ne').mpr h2
    have hc0_val : c0.toReal = 1 - n4RefW P := by
      have h1 : (∫ _ : ℝ, (1 : ℝ) ∂(P : Measure ℝ)) = 1 := by simp
      have h2 := h1.symm.trans (hint_atomic (fun _ => (1 : ℝ)))
      linarith [hca_val, hcb_val, hP.n4Ref_weights_sum]
    have hca_eq : ca = ENNReal.ofReal (halfAbsMean P / n4RefA P) := by
      rw [← hca_val, ENNReal.ofReal_toReal hca_fin]
    have hc0_eq : c0 = ENNReal.ofReal (1 - n4RefW P) := by
      rw [← hc0_val, ENNReal.ofReal_toReal hc0_fin]
    have hcb_eq : cb = ENNReal.ofReal (halfAbsMean P / n4RefB P) := by
      rw [← hcb_val, ENNReal.ofReal_toReal hcb_fin]
    apply ProbabilityMeasure.toMeasure_injective
    change (P : Measure ℝ) = n4ReferenceMeasure P
    rw [hP_decomp, hca_eq, hc0_eq, hcb_eq]
    rfl
  · intro hPQ
    have hcoe : (P : Measure ℝ) = n4ReferenceMeasure P := by
      have := congrArg (fun μ : ProbabilityMeasure ℝ => (μ : Measure ℝ)) hPQ
      exact this
    rw [hcoe, integral_n4ReferenceMeasure hP (n4ExcessIntegrand P)]
    have h1 : n4ExcessIntegrand P (-n4RefA P) = 0 :=
      (n4ExcessIntegrand_eq_zero_iff hP (-n4RefA P)).mpr (Or.inl rfl)
    have h2 : n4ExcessIntegrand P 0 = 0 :=
      (n4ExcessIntegrand_eq_zero_iff hP 0).mpr (Or.inr (Or.inl rfl))
    have h3 : n4ExcessIntegrand P (n4RefB P) = 0 :=
      (n4ExcessIntegrand_eq_zero_iff hP (n4RefB P)).mpr (Or.inr (Or.inr rfl))
    rw [h1, h2, h3]
    ring

/-- **Physical third-moment identity (`j:finite:n4-physical-moments`, first equation,
`main.tex`, line 2330):**
`E[X^3] = b - a + E[sgn(X) W(X)]` for every standardized law `P`. -/
theorem integral_cube_eq_n4Physical {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    (∫ x : ℝ, x ^ 3 ∂(P : Measure ℝ)) =
      n4RefB P - n4RefA P +
        ∫ x : ℝ, realSign x * n4ExcessIntegrand P x ∂(P : Measure ℝ) := by
  have hu_pos : 0 < halfAbsMean P := hP.halfAbsMean_pos
  have hfun : (fun x : ℝ => realSign x * n4ExcessIntegrand P x) =
      fun x : ℝ =>
        1 * x ^ 3 + (-2 * n4RefB P) * max x 0 ^ 2 + n4RefB P ^ 2 * max x 0 +
          (2 * n4RefA P) * max (-x) 0 ^ 2 + (-n4RefA P ^ 2) * max (-x) 0 := by
    funext x
    unfold realSign n4ExcessIntegrand
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hnp : ¬ 0 < x := not_lt.mpr hx.le
      simp only [hnp, ↓reduceIte, hx, max_eq_right hx.le, max_eq_left (neg_nonneg.mpr hx.le)]
      ring
    · simp
    · simp only [hx, ↓reduceIte, max_eq_left hx.le, max_eq_right (neg_nonpos.mpr hx.le)]
      ring
  have hint :
      (∫ x : ℝ, realSign x * n4ExcessIntegrand P x ∂(P : Measure ℝ)) =
        (∫ x : ℝ, x ^ 3 ∂(P : Measure ℝ)) - 2 * n4RefB P * posSecondMoment P +
          n4RefB P ^ 2 * halfAbsMean P + 2 * n4RefA P * negSecondMoment P -
          n4RefA P ^ 2 * halfAbsMean P := by
    rw [hfun,
      integral_lin5' hP.integrable_cube (integrable_max_sq_pos hP)
        (integrable_max_pos hP) (integrable_max_sq_neg hP) (integrable_max_neg hP),
      ← halfAbsMean_eq_integral_max P, integral_max_neg_eq_halfAbsMean hP,
      integral_max_sq_pos_eq, integral_max_sq_neg_eq]
    ring
  have halg :
      2 * n4RefB P * posSecondMoment P - n4RefB P ^ 2 * halfAbsMean P -
          2 * n4RefA P * negSecondMoment P + n4RefA P ^ 2 * halfAbsMean P =
        n4RefB P - n4RefA P := by
    have hub : posSecondMoment P = n4RefB P * halfAbsMean P :=
      (div_mul_cancel₀ _ hu_pos.ne').symm
    have hua : negSecondMoment P = n4RefA P * halfAbsMean P :=
      (div_mul_cancel₀ _ hu_pos.ne').symm
    have hsum1 : (n4RefA P + n4RefB P) * halfAbsMean P = 1 := by
      linarith [hua, hub, posSecondMoment_add_negSecondMoment hP]
    calc
      2 * n4RefB P * posSecondMoment P - n4RefB P ^ 2 * halfAbsMean P -
          2 * n4RefA P * negSecondMoment P + n4RefA P ^ 2 * halfAbsMean P
        = (n4RefB P - n4RefA P) * ((n4RefA P + n4RefB P) * halfAbsMean P) := by
          rw [hub, hua]; ring
      _ = n4RefB P - n4RefA P := by rw [hsum1, mul_one]
  linarith

/-- **Physical fourth-moment identity (`j:finite:n4-physical-moments`, second equation,
`main.tex`, line 2331):**
whenever `Integrable (fun x => x ^ 4) P`,
`E[X^4] = a^2 - a b + b^2 + E[(|X| + 2 c(X)) W(X)]`. -/
theorem integral_pow_four_eq_n4Physical {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ)) :
    (∫ x : ℝ, x ^ 4 ∂(P : Measure ℝ)) =
      n4RefA P ^ 2 - n4RefA P * n4RefB P + n4RefB P ^ 2 +
        ∫ x : ℝ, (|x| + 2 * n4ScaleC P x) * n4ExcessIntegrand P x ∂(P : Measure ℝ) := by
  have hu_pos : 0 < halfAbsMean P := hP.halfAbsMean_pos
  have hfun : (fun x : ℝ => (|x| + 2 * n4ScaleC P x) * n4ExcessIntegrand P x) =
      fun x : ℝ =>
        1 * x ^ 4 + (-3 * n4RefB P ^ 2) * max x 0 ^ 2 + (2 * n4RefB P ^ 3) * max x 0 +
          (-3 * n4RefA P ^ 2) * max (-x) 0 ^ 2 + (2 * n4RefA P ^ 3) * max (-x) 0 := by
    funext x
    unfold n4ScaleC n4ExcessIntegrand
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hnp : ¬ 0 < x := not_lt.mpr hx.le
      simp only [hnp, ↓reduceIte, hx, abs_of_neg hx,
        max_eq_right hx.le, max_eq_left (neg_nonneg.mpr hx.le)]
      ring
    · simp
    · simp only [hx, ↓reduceIte, abs_of_pos hx,
        max_eq_left hx.le, max_eq_right (neg_nonpos.mpr hx.le)]
      ring
  have hint :
      (∫ x : ℝ, (|x| + 2 * n4ScaleC P x) * n4ExcessIntegrand P x ∂(P : Measure ℝ)) =
        (∫ x : ℝ, x ^ 4 ∂(P : Measure ℝ)) - 3 * n4RefB P ^ 2 * posSecondMoment P +
          2 * n4RefB P ^ 3 * halfAbsMean P - 3 * n4RefA P ^ 2 * negSecondMoment P +
          2 * n4RefA P ^ 3 * halfAbsMean P := by
    rw [hfun,
      integral_lin5' h4 (integrable_max_sq_pos hP)
        (integrable_max_pos hP) (integrable_max_sq_neg hP) (integrable_max_neg hP),
      ← halfAbsMean_eq_integral_max P, integral_max_neg_eq_halfAbsMean hP,
      integral_max_sq_pos_eq, integral_max_sq_neg_eq]
    ring
  have halg :
      3 * n4RefB P ^ 2 * posSecondMoment P - 2 * n4RefB P ^ 3 * halfAbsMean P +
          3 * n4RefA P ^ 2 * negSecondMoment P - 2 * n4RefA P ^ 3 * halfAbsMean P =
        n4RefA P ^ 2 - n4RefA P * n4RefB P + n4RefB P ^ 2 := by
    have hub : posSecondMoment P = n4RefB P * halfAbsMean P :=
      (div_mul_cancel₀ _ hu_pos.ne').symm
    have hua : negSecondMoment P = n4RefA P * halfAbsMean P :=
      (div_mul_cancel₀ _ hu_pos.ne').symm
    have hsum1 : (n4RefA P + n4RefB P) * halfAbsMean P = 1 := by
      linarith [hua, hub, posSecondMoment_add_negSecondMoment hP]
    calc
      3 * n4RefB P ^ 2 * posSecondMoment P - 2 * n4RefB P ^ 3 * halfAbsMean P +
          3 * n4RefA P ^ 2 * negSecondMoment P - 2 * n4RefA P ^ 3 * halfAbsMean P
        = (n4RefA P ^ 2 - n4RefA P * n4RefB P + n4RefB P ^ 2) *
            ((n4RefA P + n4RefB P) * halfAbsMean P) := by
          rw [hub, hua]; ring
      _ = n4RefA P ^ 2 - n4RefA P * n4RefB P + n4RefB P ^ 2 := by rw [hsum1, mul_one]
  linarith

/-! ## 3. Refined `n = 4` Gaussian Envelope and Proposition `j:finite:n4-localization` -/

private theorem abs_gaussianDensityD3_le_three_halves_phi0 (x : ℝ) :
    |gaussianDensityD3 x| ≤ (3 / 2 : ℝ) * gaussianPDFReal 0 1 0 := by
  -- Use `t * (3 - t)^2 ≤ (9 / 4) * exp t` for `t = x^2 ≥ 0` (`C25`).
  have ht : 0 ≤ x ^ 2 := sq_nonneg x
  have hcubic : x ^ 2 * (3 - x ^ 2) ^ 2 ≤ (9 / 4 : ℝ) * Real.exp (x ^ 2) := by
    rcases le_total (x ^ 2) 3 with ht3 | ht3
    · have hid := certFiniteN4GaussCubic (x ^ 2)
      have hnonneg : 0 ≤ (5 / 8 : ℝ) * (x ^ 2) ^ 2 * (3 - x ^ 2) :=
        mul_nonneg (by positivity) (by linarith)
      have hsq : 0 ≤ (3 / 4 : ℝ) * (7 * (x ^ 2 - 9 / 14) ^ 2 + 3 / 28) := by positivity
      have hexp :
          1 + x ^ 2 + (1 / 2) * (x ^ 2) ^ 2 + (1 / 6) * (x ^ 2) ^ 3 ≤ Real.exp (x ^ 2) := by
        refine le_trans ?_ (Real.sum_le_exp_of_nonneg ht 4)
        simp [Finset.sum_range_succ, Nat.factorial]
        linarith
      linarith
    · have hs : 0 ≤ x ^ 2 - 3 := by linarith
      have hid :
          (9 / 4 : ℝ) * (1 + x ^ 2 + (1 / 2) * (x ^ 2) ^ 2 + (1 / 6) * (x ^ 2) ^ 3 +
            (1 / 24) * (x ^ 2) ^ 4) - x ^ 2 * (3 - x ^ 2) ^ 2 =
            (3 / 32 : ℝ) * (x ^ 2 - 3) ^ 4 + (1 / 2) * (x ^ 2 - 3) ^ 3 +
              (105 / 16) * (x ^ 2 - 3) ^ 2 + (117 / 4) * (x ^ 2 - 3) + 1179 / 32 := by ring
      have hnn :
          0 ≤ (3 / 32 : ℝ) * (x ^ 2 - 3) ^ 4 + (1 / 2) * (x ^ 2 - 3) ^ 3 +
            (105 / 16) * (x ^ 2 - 3) ^ 2 + (117 / 4) * (x ^ 2 - 3) + 1179 / 32 := by positivity
      have hexp :
          1 + x ^ 2 + (1 / 2) * (x ^ 2) ^ 2 + (1 / 6) * (x ^ 2) ^ 3 +
            (1 / 24) * (x ^ 2) ^ 4 ≤ Real.exp (x ^ 2) := by
        refine le_trans ?_ (Real.sum_le_exp_of_nonneg ht 5)
        simp [Finset.sum_range_succ, Nat.factorial]
        linarith
      linarith
  have hd3_sq :
      gaussianDensityD3 x ^ 2 =
        (x ^ 2 * (3 - x ^ 2) ^ 2) * gaussianPDFReal 0 1 0 ^ 2 * Real.exp (-(x ^ 2)) := by
    unfold gaussianDensityD3
    rw [gaussianPDFReal_std_eq x]
    have hexp_sq : Real.exp (-x ^ 2 / 2) ^ 2 = Real.exp (-(x ^ 2)) := by
      rw [sq, ← Real.exp_add]
      congr 1; ring
    calc
      ((3 * x - x ^ 3) * (gaussianPDFReal 0 1 0 * Real.exp (-x ^ 2 / 2))) ^ 2
        = (3 * x - x ^ 3) ^ 2 * gaussianPDFReal 0 1 0 ^ 2 * Real.exp (-x ^ 2 / 2) ^ 2 := by ring
      _ = (x ^ 2 * (3 - x ^ 2) ^ 2) * gaussianPDFReal 0 1 0 ^ 2 * Real.exp (-(x ^ 2)) := by
        rw [hexp_sq]; ring
  have hcancel : Real.exp (x ^ 2) * Real.exp (-(x ^ 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hsq_le : |gaussianDensityD3 x| ^ 2 ≤ ((3 / 2 : ℝ) * gaussianPDFReal 0 1 0) ^ 2 := by
    rw [sq_abs, hd3_sq]
    have hm1 := mul_le_mul_of_nonneg_right hcubic (gaussianPDFReal 0 1 0 ^ 2 |> fun _ => sq_nonneg (gaussianPDFReal 0 1 0))
    have hm2 := mul_le_mul_of_nonneg_right hm1 (Real.exp_nonneg (-(x ^ 2)))
    calc
      x ^ 2 * (3 - x ^ 2) ^ 2 * gaussianPDFReal 0 1 0 ^ 2 * Real.exp (-(x ^ 2))
        ≤ 9 / 4 * Real.exp (x ^ 2) * gaussianPDFReal 0 1 0 ^ 2 * Real.exp (-(x ^ 2)) := hm2
      _ = ((3 / 2 : ℝ) * gaussianPDFReal 0 1 0) ^ 2 * (Real.exp (x ^ 2) * Real.exp (-(x ^ 2))) := by ring
      _ = ((3 / 2 : ℝ) * gaussianPDFReal 0 1 0) ^ 2 := by rw [hcancel, mul_one]
  have hrhs_nn : 0 ≤ (3 / 2 : ℝ) * gaussianPDFReal 0 1 0 :=
    mul_nonneg (by norm_num) (gaussianPDFReal_nonneg 0 1 0)
  nlinarith [abs_nonneg (gaussianDensityD3 x)]

/-- **Refined `n = 4` Gaussian contact envelope (`main.tex`, lines 2360–2366):**
`|predecessorGaussianTerm 4 H y| < (1 / 6) * φ(0) * |y|^3 + |y| / 5 + 1 / 15`
uniformly for all `H, y : ℝ`. -/
theorem abs_predecessorGaussianTerm_four_lt (H y : ℝ) :
    |predecessorGaussianTerm 4 H y| <
      (1 / 6 : ℝ) * gaussianPDFReal 0 1 0 * |y| ^ 3 + |y| / 5 + 1 / 15 := by
  rw [predecessorGaussianTerm_eq_scaled 4 (by decide) H y]
  have hw4 : (0 : ℝ) < (4 : ℝ) := by norm_num
  have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  -- Spatial third-derivative bound with exact `φ(0)` retained (`|gaussianScaledD3 4 x| ≤ φ(0) / 8`).
  have hd3_phi0 : ∀ x : ℝ, |gaussianScaledD3 4 x| ≤ gaussianPDFReal 0 1 0 / 8 := by
    intro x
    unfold gaussianScaledD3
    rw [hsqrt4, show (4 : ℝ) * 2 = 8 by norm_num,
      abs_div, show |(8 : ℝ)| = 8 by norm_num]
    exact div_le_div_of_nonneg_right (abs_gaussianDensityD2_le _) (by norm_num)
  have hsp :
      |gaussianScaledCDF 4 (H - y) - gaussianScaledCDF 4 H + y * gaussianScaledD1 4 H -
          y ^ 2 / 2 * gaussianScaledD2 4 H| ≤
        (gaussianPDFReal 0 1 0 / 8) * |y| ^ 3 / 6 := by
    have h := abs_second_order_remainder_le H (H - y) (gaussianPDFReal 0 1 0 / 8)
      (fun x _ => hasDerivAt_gaussianScaledCDF_x 4 x)
      (fun x _ => hasDerivAt_gaussianScaledD1_x hw4 x)
      (fun x _ => hasDerivAt_gaussianScaledD2_x hw4 x)
      (fun x _ => hd3_phi0 x)
    simpa only [sub_sub_cancel_left, neg_mul, sub_neg_eq_add, neg_sq, abs_neg] using h
  have hdiff := gaussianScaled_D2_difference hw4 H y
  rw [hsqrt4, show (4 : ℝ) * 2 = 8 by norm_num] at hdiff
  -- Variance remainder on `[3, 4]` using `|gaussianDensityD3| ≤ (3 / 2) * φ(0)` (`C25`).
  have hvar :
      |gaussianScaledCDF (4 - 1) (H - y) - gaussianScaledCDF 4 (H - y) +
          gaussianScaledD2 4 (H - y) / 2| ≤
        gaussianPDFReal 0 1 0 / 48 := by
    have hfirst (v : ℝ) (hvm : v ∈ Icc (3 : ℝ) 4) :
        HasDerivAt (fun q => gaussianScaledCDF q (H - y)) (gaussianScaledD2 v (H - y) / 2) v := by
      rcases hvm with ⟨hv3, _⟩
      exact hasDerivAt_gaussianScaledCDF_variance (by linarith) (H - y)
    have hsecond (v : ℝ) (hvm : v ∈ Icc (3 : ℝ) 4) :
        HasDerivAt (fun q => gaussianScaledD2 q (H - y) / 2) (gaussianScaledD4 v (H - y) / 4) v := by
      rcases hvm with ⟨hv3, _⟩
      convert (hasDerivAt_gaussianScaledD2_variance (by linarith) (H - y)).div_const 2 using 1
      ring
    have hb (v : ℝ) (hvm : v ∈ Icc (3 : ℝ) 4) :
        |gaussianScaledD4 v (H - y) / 4| ≤ gaussianPDFReal 0 1 0 / 24 := by
      unfold gaussianScaledD4
      have hv2 : (9 : ℝ) ≤ v ^ 2 := by nlinarith [hvm.1]
      have hd3 := abs_gaussianDensityD3_le_three_halves_phi0 ((H - y) / Real.sqrt v)
      have hdiv_eq :
          gaussianDensityD3 ((H - y) / Real.sqrt v) / v ^ 2 / 4 =
            gaussianDensityD3 ((H - y) / Real.sqrt v) / (4 * v ^ 2) := by ring
      rw [hdiv_eq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * v ^ 2)]
      calc
        |gaussianDensityD3 ((H - y) / Real.sqrt v)| / (4 * v ^ 2)
          ≤ ((3 / 2 : ℝ) * gaussianPDFReal 0 1 0) / (4 * v ^ 2) :=
            div_le_div_of_nonneg_right hd3 (by positivity)
        _ ≤ ((3 / 2 : ℝ) * gaussianPDFReal 0 1 0) / (4 * 9) :=
            div_le_div_of_nonneg_left
              (mul_nonneg (by norm_num) (gaussianPDFReal_nonneg 0 1 0))
              (by norm_num) (by linarith)
        _ = gaussianPDFReal 0 1 0 / 24 := by ring
    have h := abs_first_order_remainder_right_le (a := (3 : ℝ)) (b := 4) (by norm_num)
      hfirst hsecond hb
    have he :
        gaussianScaledCDF (4 - 1) (H - y) - gaussianScaledCDF 4 (H - y) +
            gaussianScaledD2 4 (H - y) / 2 =
          -(gaussianScaledCDF 4 (H - y) - gaussianScaledCDF 3 (H - y) -
            (4 - 3) * (gaussianScaledD2 4 (H - y) / 2)) := by
      have h41 : (4 - 1 : ℝ) = 3 := by norm_num
      rw [h41]; ring
    rw [he, abs_neg]
    calc
      |gaussianScaledCDF 4 (H - y) - gaussianScaledCDF 3 (H - y) -
          (4 - 3) * (gaussianScaledD2 4 (H - y) / 2)|
        ≤ gaussianPDFReal 0 1 0 / 24 * (4 - 3) ^ 2 / 2 := h
      _ = gaussianPDFReal 0 1 0 / 48 := by ring
  change |gaussianScaledContactTerm 4 H y| < _
  rw [gaussianScaledContactTerm_decomposition 4 H y, abs_mul,
    show (4 : ℝ) * Real.sqrt 4 = 8 by norm_num [hsqrt4],
    show |(8 : ℝ)| = 8 by norm_num]
  have hphi0_lt : gaussianPDFReal 0 1 0 < (2 / 5 : ℝ) := gaussianPDFReal_zero_lt_two_fifths
  calc
    8 * |(gaussianScaledCDF 4 (H - y) - gaussianScaledCDF 4 H +
            y * gaussianScaledD1 4 H - y ^ 2 / 2 * gaussianScaledD2 4 H) +
          (gaussianScaledD2 4 H - gaussianScaledD2 4 (H - y)) / 2 +
          (gaussianScaledCDF (4 - 1) (H - y) - gaussianScaledCDF 4 (H - y) +
            gaussianScaledD2 4 (H - y) / 2)|
      ≤ 8 * (|gaussianScaledCDF 4 (H - y) - gaussianScaledCDF 4 H +
              y * gaussianScaledD1 4 H - y ^ 2 / 2 * gaussianScaledD2 4 H| +
            |(gaussianScaledD2 4 H - gaussianScaledD2 4 (H - y)) / 2| +
            |gaussianScaledCDF (4 - 1) (H - y) - gaussianScaledCDF 4 (H - y) +
              gaussianScaledD2 4 (H - y) / 2|) := by
        gcongr
        exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ 8 * ((gaussianPDFReal 0 1 0 / 8) * |y| ^ 3 / 6 +
            ((2 / 5 : ℝ) / 8) * |y| / 2 + gaussianPDFReal 0 1 0 / 48) := by
        rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
        gcongr
    _ = (1 / 6 : ℝ) * gaussianPDFReal 0 1 0 * |y| ^ 3 + |y| / 5 +
          (1 / 6 : ℝ) * gaussianPDFReal 0 1 0 := by ring
    _ < (1 / 6 : ℝ) * gaussianPDFReal 0 1 0 * |y| ^ 3 + |y| / 5 + 1 / 15 := by
        linarith

/-- **Proposition `j:finite:n4-localization` (`main.tex`, lines 2339–2376):**
Let `optimalConstant 3 ≤ finiteConstK3` and `(256 / 625 : ℝ) < optimalConstant 4`, and let
`(P, H)` be any positive closed-CDF maximizing pair for `optimalConstant 4` satisfying
`thirdAbsoluteMoment P < 46 / 25`. Then:
1. `n4RefW P ∈ Ioc (625 / 2116) 1`,
2. `|signedSecondMoment P| < 321 / 500`,
3. `(P : Measure ℝ).support ⊆ Ioo (-101 / 25) (101 / 25)`,
4. `∀ᵐ x ∂P, |x| ≤ 17 / 4` and `|signedSecondMoment P| ≤ 13 / 20`. -/
theorem n4_optimizer_localization
    (hK3 : optimalConstant 3 ≤ finiteConstK3)
    (hC4 : (256 / 625 : ℝ) < optimalConstant 4)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {H : ℝ}
    (hmax : Real.sqrt (4 : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P 4 H - gaussianCDF (H / Real.sqrt (4 : ℝ))) = optimalConstant 4)
    (hrho : thirdAbsoluteMoment P < (46 / 25 : ℝ)) :
    n4RefW P ∈ Ioc (625 / 2116 : ℝ) 1 ∧
      |signedSecondMoment P| < (321 / 500 : ℝ) ∧
      (P : Measure ℝ).support ⊆ Ioo (-(101 / 25 : ℝ)) (101 / 25 : ℝ) ∧
      (∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (17 / 4 : ℝ)) ∧
      |signedSecondMoment P| ≤ (13 / 20 : ℝ) := by
  -- Part 1: `625 / 2116 < n4RefW P ≤ 1` from `r ≤ ρ < 46 / 25` and `r^2 ≥ 1 / w`.
  have hw_Ioc0 : n4RefW P ∈ Ioc (0 : ℝ) 1 := hP.n4RefW_mem_Ioc
  have hr_le_rho : n4RefR P ≤ thirdAbsoluteMoment P := (integral_n4ExcessIntegrand_eq hP).2
  have hr_lt : n4RefR P < (46 / 25 : ℝ) := lt_of_le_of_lt hr_le_rho hrho
  have hw_gt : (625 / 2116 : ℝ) < n4RefW P := by
    have hb : |signedSecondMoment P| < 1 := hP.abs_signedSecondMoment_lt_one
    have hden : 0 < 1 - signedSecondMoment P ^ 2 := by
      nlinarith [sq_abs (signedSecondMoment P), abs_nonneg (signedSecondMoment P)]
    have hw_pos : 0 < n4RefW P := hw_Ioc0.1
    have hprod_pos : 0 < n4RefW P * (1 - signedSecondMoment P ^ 2) := mul_pos hw_pos hden
    have h1_le_num : (1 : ℝ) ≤ (1 + signedSecondMoment P ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (signedSecondMoment P)]
    have hden_le_one : 1 - signedSecondMoment P ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg (signedSecondMoment P)]
    have hr_pos : 0 < n4RefR P := by
      unfold n4RefR
      exact div_pos (by positivity) (Real.sqrt_pos.mpr hprod_pos)
    have hr_sq_lt : n4RefR P ^ 2 < (2116 / 625 : ℝ) := by nlinarith
    have hr_sq_eq :
        n4RefR P ^ 2 =
          (1 + signedSecondMoment P ^ 2) ^ 2 / (n4RefW P * (1 - signedSecondMoment P ^ 2)) := by
      unfold n4RefR
      rw [div_pow, Real.sq_sqrt hprod_pos.le]
    have hinv_le : 1 / n4RefW P ≤ n4RefR P ^ 2 := by
      rw [hr_sq_eq, div_le_div_iff₀ hw_pos hprod_pos]
      have h1 : 1 * (n4RefW P * (1 - signedSecondMoment P ^ 2)) ≤ n4RefW P := by
        nlinarith
      have h2 : n4RefW P ≤ (1 + signedSecondMoment P ^ 2) ^ 2 * n4RefW P := by
        nlinarith
      exact h1.trans h2
    have hinv_lt : 1 / n4RefW P < (2116 / 625 : ℝ) := lt_of_le_of_lt hinv_le hr_sq_lt
    rw [div_lt_iff₀ hw_pos] at hinv_lt
    linarith
  -- Part 2: `|β| < 321 / 500` via `BetaMomentCap.abs_signedSecondMoment_lt_of_rho_le`.
  have hbeta_lt : |signedSecondMoment P| < (321 / 500 : ℝ) :=
    hP.abs_signedSecondMoment_lt_of_rho_le hrho.le (by norm_num) (by norm_num)
  -- Part 3: Support contraction `supp P ⊆ (-101/25, 101/25)` via `predecessor_contact_of_attains`,
  -- `abs_predecessorGaussianTerm_four_lt`, `certFiniteN4B4Neg`, and `certFiniteN4InewNeg`.
  have hsupp : (P : Measure ℝ).support ⊆ Ioo (-(101 / 25 : ℝ)) (101 / 25 : ℝ) := by
    intro y hy
    by_contra hnot
    have hy_ge : (101 / 25 : ℝ) ≤ |y| := by
      rw [mem_Ioo, ← abs_lt] at hnot
      exact not_lt.mp hnot
    set R : ℝ := |y|
    have hR4 : (4 : ℝ) ≤ R := by linarith
    have hcontact := predecessor_contact_of_attains hP 4 (by decide) H finiteConstK3
      (by simpa using hK3) (by simpa using hmax) y hy
    -- Bound `supportScaleExcess 4 < 1 / 8` from `supportScale 4 = √(4/3) < 37 / 32`.
    have hs4_lt : supportScale (4 : ℝ) < (37 / 32 : ℝ) := by
      unfold supportScale
      have hsub : (4 : ℝ) / (4 - 1) = 4 / 3 := by norm_num
      rw [hsub]
      have hsq : Real.sqrt (4 / 3 : ℝ) ^ 2 = 4 / 3 := Real.sq_sqrt (by norm_num)
      have hnn : 0 ≤ Real.sqrt (4 / 3 : ℝ) := Real.sqrt_nonneg _
      nlinarith
    have he4_lt : supportScaleExcess (4 : ℝ) < (1 / 8 : ℝ) := by
      unfold supportScaleExcess
      linarith
    have he4_pos : 0 < supportScaleExcess (4 : ℝ) := supportScaleExcess_pos (by norm_num)
    have hrho_pos : 0 < thirdAbsoluteMoment P := hP.thirdAbsoluteMoment_pos
    have hrho_e4 :
        thirdAbsoluteMoment P * supportScaleExcess (4 : ℝ) < (23 / 100 : ℝ) := by
      calc
        thirdAbsoluteMoment P * supportScaleExcess (4 : ℝ)
          < (46 / 25 : ℝ) * (1 / 8 : ℝ) :=
            mul_lt_mul'' hrho he4_lt hrho_pos.le he4_pos.le
        _ = 23 / 100 := by norm_num
    -- Discard `ρ * supportScale 4 * 4 * (K_3 - C_4) < 0` since `K_3 < 409 / 1000 < 256 / 625 < C_4`.
    have hK3_lt_C4 : finiteConstK3 < optimalConstant 4 :=
      certFiniteConstK3_upper.trans <| (by norm_num : (409 / 1000 : ℝ) < 256 / 625).trans hC4
    have hs4_pos : 0 < supportScale (4 : ℝ) := supportScale_pos (by norm_num)
    have hgap_neg :
        thirdAbsoluteMoment P * supportScale ((4 : Nat) : ℝ) * ((4 : Nat) : ℝ) *
          (finiteConstK3 - optimalConstant 4) < 0 := by
      have hpos : 0 < thirdAbsoluteMoment P * supportScale ((4 : Nat) : ℝ) * ((4 : Nat) : ℝ) :=
        mul_pos (mul_pos hrho_pos (by simpa using hs4_pos)) (by norm_num)
      nlinarith
    -- Bound the `C_4` bracket by `B_4(R) < 0` (`certFiniteN4B4Neg`).
    have hbeta_term : 3 * signedSecondMoment P * y ≤ (963 / 500 : ℝ) * R := by
      have h1 : 3 * signedSecondMoment P * y ≤ 3 * |signedSecondMoment P| * |y| := by
        have habs := le_abs_self (signedSecondMoment P * y)
        rw [abs_mul] at habs
        linarith
      have h2 : 3 * |signedSecondMoment P| * R ≤ 3 * (321 / 500 : ℝ) * R := by
        have hR_nn : 0 ≤ R := abs_nonneg y
        nlinarith [hbeta_lt.le]
      dsimp [R] at h2 ⊢
      linarith
    have hrho_y2 :
        (3 / 2 : ℝ) * thirdAbsoluteMoment P * y ^ 2 ≤ (69 / 25 : ℝ) * R ^ 2 := by
      have hy2 : y ^ 2 = R ^ 2 := (sq_abs y).symm
      rw [hy2]
      have hR2_nn : 0 ≤ R ^ 2 := sq_nonneg R
      nlinarith [hrho.le]
    have hB4_le :
        -|y| ^ 3 + 3 / 2 * thirdAbsoluteMoment P * y ^ 2 +
            3 * signedSecondMoment P * y +
            thirdAbsoluteMoment P * supportScaleExcess ((4 : Nat) : ℝ) <
          -R ^ 3 + (69 / 25 : ℝ) * R ^ 2 + (963 / 500) * R + 23 / 100 := by
      have h4cast : ((4 : Nat) : ℝ) = (4 : ℝ) := by norm_num
      rw [h4cast]
      dsimp [R]
      linarith
    have hB4_neg : -R ^ 3 + (69 / 25 : ℝ) * R ^ 2 + (963 / 500) * R + 23 / 100 < 0 :=
      certFiniteN4B4Neg hR4
    have hC4_pos : 0 < optimalConstant 4 := by linarith
    have hC_term :
        optimalConstant 4 *
            (-|y| ^ 3 + 3 / 2 * thirdAbsoluteMoment P * y ^ 2 +
              3 * signedSecondMoment P * y +
              thirdAbsoluteMoment P * supportScaleExcess ((4 : Nat) : ℝ)) <
          (256 / 625 : ℝ) * (-R ^ 3 + (69 / 25 : ℝ) * R ^ 2 + (963 / 500) * R + 23 / 100) := by
      have h1 :
          optimalConstant 4 *
              (-|y| ^ 3 + 3 / 2 * thirdAbsoluteMoment P * y ^ 2 +
                3 * signedSecondMoment P * y +
                thirdAbsoluteMoment P * supportScaleExcess ((4 : Nat) : ℝ)) <
            optimalConstant 4 *
              (-R ^ 3 + (69 / 25 : ℝ) * R ^ 2 + (963 / 500) * R + 23 / 100) :=
        mul_lt_mul_of_pos_left hB4_le hC4_pos
      have h2 :
          optimalConstant 4 *
              (-R ^ 3 + (69 / 25 : ℝ) * R ^ 2 + (963 / 500) * R + 23 / 100) <
            (256 / 625 : ℝ) *
              (-R ^ 3 + (69 / 25 : ℝ) * R ^ 2 + (963 / 500) * R + 23 / 100) :=
        mul_lt_mul_of_neg_right hC4 hB4_neg
      exact h1.trans h2
    -- Combine with `abs_predecessorGaussianTerm_four_lt` and `certFiniteN4InewNeg`.
    have hgauss := (le_abs_self (predecessorGaussianTerm 4 H y)).trans_lt
      (abs_predecessorGaussianTerm_four_lt H y)
    have hphi0_lt : gaussianPDFReal 0 1 0 < (2 / 5 : ℝ) := gaussianPDFReal_zero_lt_two_fifths
    have hcubic_phi0 : (1 / 6 : ℝ) * gaussianPDFReal 0 1 0 * R ^ 3 ≤ (1 / 15 : ℝ) * R ^ 3 := by
      have hR3_nn : 0 ≤ R ^ 3 := by positivity
      nlinarith
    have hinew_neg := certFiniteN4InewNeg hy_ge
    dsimp [R] at hcubic_phi0 hinew_neg hC_term
    norm_num at hcontact hgap_neg
    linarith
  -- Part 4: Deduce `∀ᵐ x ∂P, |x| ≤ 17 / 4` and `|signedSecondMoment P| ≤ 13 / 20`.
  have hae_supp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ (P : Measure ℝ).support := by
    rw [ae_iff]
    exact Measure.measure_compl_support
  have hae_rstar : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (17 / 4 : ℝ) := by
    filter_upwards [hae_supp] with x hx
    have hx_oo := hsupp hx
    rw [mem_Ioo, ← abs_lt] at hx_oo
    linarith
  exact ⟨⟨hw_gt, hw_Ioc0.2⟩, hbeta_lt, hsupp, hae_rstar, by linarith⟩

end BerryEsseen

end
