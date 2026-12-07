module

public import BerryEsseen.Probability.BernoulliSharpness
public import BerryEsseen.Probability.CountCellCertificate
public import BerryEsseen.Probability.QuarticScoreComparison

/-!
# Coupled-Count Defect Budgets and the 32-Endpoint Moment Comparison (`Section dc:entry`)

This module formalizes the analytic core of **Section `dc:entry`** (`main.tex`, lines 1093–1378,
`sections/direct.tex`):

1. **Linearized shared defect budget and simultaneous noise/inward caps (`Subsection dc:budget`,
   lines 1093–1144):**
   - `bernoulliDefectProfile` (`D_B(p) = (6 + 2 √10) (p - p_*)^2 / √(p (1 - p))`), nonnegativity,
     and unique vanishing at `p = pstar`.
   - `linear_defect_budget_lower` (`eq. dc:linear-budget`): `D ≥ P₀ + ι d + β θ`.
   - `StandardizedLaw.signNoiseBudget_le_mul_inward`: `s ≤ max (q A₀) (p A₁) * (a₀ + a₁)`
     for actual sign-noise laws on `[-A₀, a₀]` and `[-a₁, A₁]`.
   - `coupled_noise_and_inward_caps` (`eq. dc:noise-cap`): simultaneous iterative bounds
     `λ ≤ E / (ι / M + β / (v_+ + Λ / n))` and `d ≤ E / (n ι)` from `n D ≤ B` (`E = B - n P₀`),
     together with cell exclusion when `E < 0` and zero noise when `E = 0`.
2. **Global `J`-step staircase domination test (`Subsection dc:checking`, `eq. dc:global-tests`,
   lines 1341–1353):**
   - `quartic_dominates_staircase_of_step_intervals`: `J` adjacent closed-interval tests on
     `[-(j+1) c, -j c]` plus `[0, ∞)` and `(-∞, -J c]` imply global domination over the
     discontinuous staircase `ψ(z) = -1_{z > 0} + R₀ max(0, ⌊-z / c⌋)` for every real `z`.
3. **Four-endpoint moment comparison (`Theorem dc:finite-test32` / `j:local:direct-finite32`,
   lines 1208–1333):**
   - `one_add_mul_sqrt_sub_one_le`: exact convexity bound `(1 + z)^(3/2) - 1 ≤ (3/2) z + (3/8) z^2`
     for all `0 ≤ z`.
   - `target_mul_rho_sub_rhoB_ge` (`eq. dc:cube-exact` & `eq. dc:cube-lower`) on actual
     `StandardizedLaw P` without dividing by `s₀`, `s₁`, or `s`.
   - `finite_cell_comparison_32_tests` and `finite_cell_comparison_16_tests`: complete proof of
     **Theorem `dc:finite-test32`** (`positiveCdfScore P n (signPhaseThreshold P n k u) < T`)
     for every actual `StandardizedLaw P` on the closed cell, including zero noise and degenerate
     support intervals.
   - `middle_row_48_from_32_endpoints`: exact algebraic proof (`lines 1326–1332`) that the
     `γ = 0, J₄ = 0` row in 48/24-test certificates follows from the two support endpoints.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace BerryEsseen

/-! ## 1. Shared defect budget and iterative noise/inward caps (`Subsection dc:budget`) -/

/-- Bernoulli two-point defect profile `D_B(p) = (6 + 2 √10) (p - pstar)^2 / √(p (1 - p))`
(`main.tex`, eq. 1100). -/
def bernoulliDefectProfile (p : ℝ) : ℝ :=
  (6 + 2 * Real.sqrt 10) * (p - pstar) ^ 2 / Real.sqrt (p * (1 - p))

/-- Nonnegativity `0 ≤ bernoulliDefectProfile p` on `(0, 1)`. -/
theorem bernoulliDefectProfile_nonneg {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    0 ≤ bernoulliDefectProfile p := by
  unfold bernoulliDefectProfile
  have hden : 0 < Real.sqrt (p * (1 - p)) := sqrt_mul_one_sub_pos_of_mem_Ioo hp
  positivity

/-- `bernoulliDefectProfile p = 0 ↔ p = pstar` on `(0, 1)` (`main.tex`, line 1143). -/
theorem bernoulliDefectProfile_eq_zero_iff {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    bernoulliDefectProfile p = 0 ↔ p = pstar := by
  unfold bernoulliDefectProfile
  have hden : 0 < Real.sqrt (p * (1 - p)) := sqrt_mul_one_sub_pos_of_mem_Ioo hp
  have hcoeff : 0 < 6 + 2 * Real.sqrt 10 := by positivity
  rw [div_eq_zero_iff, or_iff_left hden.ne', mul_eq_zero, or_iff_right hcoeff.ne',
    sq_eq_zero_iff, sub_eq_zero]

/-- Elementary convexity lower bound `1 - (3 / 2) θ ≤ (1 - θ) √(1 - θ)` for `θ ∈ [0, 1]`
(`main.tex`, line 1116). -/
theorem one_sub_mul_sqrt_ge {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    1 - (3 / 2 : ℝ) * θ ≤ (1 - θ) * Real.sqrt (1 - θ) := by
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2
  have hrhs_nn : 0 ≤ (1 - θ) * Real.sqrt (1 - θ) := mul_nonneg h1θ (Real.sqrt_nonneg _)
  rcases le_or_gt (1 - (3 / 2 : ℝ) * θ) 0 with hneg | hpos
  · exact hneg.trans hrhs_nn
  · have hθ_lt : θ < 2 / 3 := by linarith
    have hsq_rhs : ((1 - θ) * Real.sqrt (1 - θ)) ^ 2 = (1 - θ) ^ 3 := by
      rw [mul_pow, Real.sq_sqrt h1θ]
      ring
    have hdiff : ((1 - θ) * Real.sqrt (1 - θ)) ^ 2 - (1 - (3 / 2 : ℝ) * θ) ^ 2 =
        θ ^ 2 * (3 / 4 - θ) := by
      rw [hsq_rhs]
      ring
    have hdiff_nn : 0 ≤ θ ^ 2 * (3 / 4 - θ) :=
      mul_nonneg (sq_nonneg θ) (by linarith)
    nlinarith

/-- Inward displacement lower bound `(1 - d₀) (a₀ + a₁) ≤ d (1 - d) + a₀ a₁` for
`0 ≤ a₀, a₁` and `d = a₀ + a₁ ≤ d₀` (`main.tex`, line 1117). -/
theorem inward_displacement_brace_ge {a₀ a₁ d₀ : ℝ}
    (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (hd : a₀ + a₁ ≤ d₀) :
    (1 - d₀) * (a₀ + a₁) ≤ (a₀ + a₁) * (1 - (a₀ + a₁)) + a₀ * a₁ := by
  nlinarith

/-- **Linearized shared defect budget (`eq. dc:linear-budget`, `main.tex` lines 1097–1115):**
from the joint defect lower bound `D ≥ (1 - θ)^(3/2) D_B + 6 (1 / √w) (1 - θ) (d(1 - d) + a₀ a₁) + b θ`
with `w = v + s` and `θ = s / w`, one obtains `P₀ + ι d + β θ ≤ D`. -/
theorem linear_defect_budget_lower
    {D D_B P₀ v v_hi s a₀ a₁ d₀ Θ b ι β : ℝ}
    (hP₀_nn : 0 ≤ P₀) (hP₀_le : P₀ ≤ D_B)
    (hv_pos : 0 < v) (hv_hi : v ≤ v_hi) (hs_nn : 0 ≤ s)
    (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (hd_le : a₀ + a₁ ≤ d₀) (hd₀_le_one : d₀ ≤ 1)
    (hΘ_lt_one : Θ < 1) (hθ_hi : s / (v + s) ≤ Θ)
    (hι : ι ≤ 6 * (1 - Θ) * Real.sqrt ((1 - Θ) / v_hi) * (1 - d₀))
    (hβ : β ≤ b - (3 / 2 : ℝ) * P₀)
    (hjoint :
      (1 - s / (v + s)) * Real.sqrt (1 - s / (v + s)) * D_B +
          6 * (1 / Real.sqrt (v + s)) * (1 - s / (v + s)) *
            ((a₀ + a₁) * (1 - (a₀ + a₁)) + a₀ * a₁) +
          b * (s / (v + s)) ≤ D) :
    P₀ + ι * (a₀ + a₁) + β * (s / (v + s)) ≤ D := by
  set w : ℝ := v + s
  have hw_pos : 0 < w := by dsimp [w]; positivity
  set θ : ℝ := s / w
  have hθ_nn : 0 ≤ θ := div_nonneg hs_nn hw_pos.le
  have h1θ_eq : 1 - θ = v / w := by
    dsimp [θ, w]
    field_simp [hw_pos.ne']
    ring
  have hθ_le_one : θ ≤ 1 := by
    have h1θ_nn : 0 ≤ 1 - θ := by rw [h1θ_eq]; positivity
    linarith
  have h1Θ_pos : 0 < 1 - Θ := sub_pos.mpr hΘ_lt_one
  have h1θ_ge : 1 - Θ ≤ 1 - θ := by linarith
  have hv_hi_pos : 0 < v_hi := hv_pos.trans_le hv_hi
  have hscale_eq : 1 / Real.sqrt w = Real.sqrt ((1 - θ) / v) := by
    rw [h1θ_eq]
    have hdiv : v / w / v = 1 / w := by field_simp [hv_pos.ne', hw_pos.ne']
    rw [hdiv, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hscale_ge : Real.sqrt ((1 - Θ) / v_hi) ≤ 1 / Real.sqrt w := by
    rw [hscale_eq]
    apply Real.sqrt_le_sqrt
    calc
      (1 - Θ) / v_hi ≤ (1 - θ) / v_hi := div_le_div_of_nonneg_right h1θ_ge hv_hi_pos.le
      _ ≤ (1 - θ) / v := div_le_div_of_nonneg_left (by linarith) hv_pos hv_hi
  have hd_nn : 0 ≤ a₀ + a₁ := add_nonneg ha₀ ha₁
  have h1d₀_nn : 0 ≤ 1 - d₀ := sub_nonneg.mpr hd₀_le_one
  have hbrace := inward_displacement_brace_ge ha₀ ha₁ hd_le
  have hinw_ge :
      6 * (1 - Θ) * Real.sqrt ((1 - Θ) / v_hi) * (1 - d₀) * (a₀ + a₁) ≤
        6 * (1 / Real.sqrt w) * (1 - θ) * ((a₀ + a₁) * (1 - (a₀ + a₁)) + a₀ * a₁) := by
    have hc1 :
        6 * (1 - Θ) * Real.sqrt ((1 - Θ) / v_hi) ≤ 6 * (1 / Real.sqrt w) * (1 - θ) := by
      have hm := mul_le_mul h1θ_ge hscale_ge (Real.sqrt_nonneg _) (by linarith)
      linarith
    have hc2 := mul_le_mul hc1 hbrace (mul_nonneg h1d₀_nn hd_nn) (by positivity)
    linarith
  have hι_term : ι * (a₀ + a₁) ≤
      6 * (1 / Real.sqrt w) * (1 - θ) * ((a₀ + a₁) * (1 - (a₀ + a₁)) + a₀ * a₁) :=
    (mul_le_mul_of_nonneg_right hι hd_nn).trans hinw_ge
  have hpow_ge := one_sub_mul_sqrt_ge ⟨hθ_nn, hθ_le_one⟩
  have hDB_term :
      P₀ + (b - (3 / 2 : ℝ) * P₀) * θ ≤
        (1 - θ) * Real.sqrt (1 - θ) * D_B + b * θ := by
    have h1 : (1 - (3 / 2 : ℝ) * θ) * P₀ ≤ (1 - θ) * Real.sqrt (1 - θ) * P₀ :=
      mul_le_mul_of_nonneg_right hpow_ge hP₀_nn
    have h2 : (1 - θ) * Real.sqrt (1 - θ) * P₀ ≤ (1 - θ) * Real.sqrt (1 - θ) * D_B :=
      mul_le_mul_of_nonneg_left hP₀_le (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
    linarith
  have hβ_term : β * θ ≤ (b - (3 / 2 : ℝ) * P₀) * θ :=
    mul_le_mul_of_nonneg_right hβ hθ_nn
  linarith

/-- Variance-to-inward bound `signNoiseBudget P ≤ M * (a₀ + a₁)` for any `StandardizedLaw P`
whose sign noises lie in `[-A₀, a₀]` and `[-a₁, A₁]` a.e. (`main.tex`, lines 1130–1131). -/
theorem StandardizedLaw.signNoiseBudget_le_mul_inward
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {A₀ a₀ a₁ A₁ M : ℝ}
    (hA₀ : 0 ≤ A₀) (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (hA₁ : 0 ≤ A₁)
    (hB₀ : ∀ᵐ x ∂Mixture.negativeSignNoise P, -A₀ ≤ x ∧ x ≤ a₀)
    (hB₁ : ∀ᵐ x ∂Mixture.positiveSignNoise P, -a₁ ≤ x ∧ x ≤ A₁)
    (hM : max ((P (Set.Ioi 0)ᶜ : ℝ) * A₀) ((P (Set.Ioi 0) : ℝ) * A₁) ≤ M) :
    Mixture.signNoiseBudget P ≤ M * (a₀ + a₁) := by
  have hs₀ : (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) ≤ A₀ * a₀ :=
    (centered_bounded_moments measurable_id (Mixture.signNoises_centered hP).1 hA₀ ha₀ hB₀).2.1
  have hs₁ : (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) ≤ a₁ * A₁ :=
    (centered_bounded_moments measurable_id (Mixture.signNoises_centered hP).2 ha₁ hA₁ hB₁).2.1
  have hq_nn : 0 ≤ (P (Set.Ioi 0)ᶜ : ℝ) := NNReal.coe_nonneg _
  have hp_nn : 0 ≤ (P (Set.Ioi 0) : ℝ) := NNReal.coe_nonneg _
  have hqA₀ : (P (Set.Ioi 0)ᶜ : ℝ) * A₀ ≤ M := (le_max_left _ _).trans hM
  have hpA₁ : (P (Set.Ioi 0) : ℝ) * A₁ ≤ M := (le_max_right _ _).trans hM
  unfold Mixture.signNoiseBudget
  have ht₀ : (P (Set.Ioi 0)ᶜ : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) ≤ M * a₀ := by
    calc
      (P (Set.Ioi 0)ᶜ : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) ≤
          (P (Set.Ioi 0)ᶜ : ℝ) * (A₀ * a₀) := mul_le_mul_of_nonneg_left hs₀ hq_nn
      _ = ((P (Set.Ioi 0)ᶜ : ℝ) * A₀) * a₀ := by ring
      _ ≤ M * a₀ := mul_le_mul_of_nonneg_right hqA₀ ha₀
  have ht₁ : (P (Set.Ioi 0) : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) ≤ M * a₁ := by
    calc
      (P (Set.Ioi 0) : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) ≤
          (P (Set.Ioi 0) : ℝ) * (a₁ * A₁) := mul_le_mul_of_nonneg_left hs₁ hp_nn
      _ = ((P (Set.Ioi 0) : ℝ) * A₁) * a₁ := by ring
      _ ≤ M * a₁ := mul_le_mul_of_nonneg_right hpA₁ ha₁
  linarith

/-- **Simultaneous coupled noise and inward caps (`eq. dc:noise-cap`, `main.tex` lines 1129–1143):**
from `P₀ + ι d + β (s / (v + s)) ≤ D` and `n D ≤ B` (`E = B - n P₀`), one obtains `0 ≤ E`
(hence cell exclusion when `E < 0`), `d ≤ E / (n ι)`, and
`n s ≤ E / (ι / M + β / (v_+ + Λ / n))`, with `d = 0 ∧ n s = 0` when `E = 0`. -/
theorem coupled_noise_and_inward_caps
    {n : ℕ} (hn : 0 < n)
    {D B P₀ ι β d s v v_hi M Λ : ℝ}
    (hd_nn : 0 ≤ d) (hs_nn : 0 ≤ s)
    (hv_pos : 0 < v) (hv_hi : v ≤ v_hi)
    (hι_pos : 0 < ι) (hM_pos : 0 < M) (hβ_nn : 0 ≤ β) (hΛ_nn : 0 ≤ Λ)
    (hs_le : s ≤ M * d) (hlam_le : (n : ℝ) * s ≤ Λ)
    (hlin : P₀ + ι * d + β * (s / (v + s)) ≤ D)
    (hbudget : (n : ℝ) * D ≤ B) :
    let E := B - (n : ℝ) * P₀
    0 ≤ E ∧
      d ≤ E / ((n : ℝ) * ι) ∧
      (n : ℝ) * s ≤ E / (ι / M + β / (v_hi + Λ / (n : ℝ))) ∧
      (E = 0 → d = 0 ∧ (n : ℝ) * s = 0) := by
  dsimp only
  set E : ℝ := B - (n : ℝ) * P₀
  set lam : ℝ := (n : ℝ) * s
  have hnR_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hw_pos : 0 < v + s := by positivity
  have hv_hi_pos : 0 < v_hi := hv_pos.trans_le hv_hi
  have hw_hi_pos : 0 < v_hi + Λ / (n : ℝ) := by positivity
  have hθ_nn : 0 ≤ s / (v + s) := div_nonneg hs_nn hw_pos.le
  have hsum_le_E : (n : ℝ) * (ι * d) + (n : ℝ) * (β * (s / (v + s))) ≤ E := by
    have hm := mul_le_mul_of_nonneg_left hlin hnR_pos.le
    dsimp [E]
    linarith
  have hterm1_nn : 0 ≤ (n : ℝ) * (ι * d) := by positivity
  have hterm2_nn : 0 ≤ (n : ℝ) * (β * (s / (v + s))) := by positivity
  have hE_nn : 0 ≤ E := by linarith
  have hd_cap : d ≤ E / ((n : ℝ) * ι) := by
    rw [le_div_iff₀ (mul_pos hnR_pos hι_pos)]
    linarith
  have hd_ge_lam : (ι / M) * lam ≤ (n : ℝ) * (ι * d) := by
    have hmul : (n : ℝ) * ι * s ≤ (n : ℝ) * ι * (M * d) :=
      mul_le_mul_of_nonneg_left hs_le (by positivity)
    rw [div_mul_eq_mul_div, div_le_iff₀ hM_pos]
    dsimp [lam]
    linarith
  have hw_le_hi : v + s ≤ v_hi + Λ / (n : ℝ) := by
    have hs_div : s ≤ Λ / (n : ℝ) := by
      rw [le_div_iff₀ hnR_pos]
      dsimp [lam] at hlam_le
      linarith
    linarith
  have hβ_ge_lam : (β / (v_hi + Λ / (n : ℝ))) * lam ≤ (n : ℝ) * (β * (s / (v + s))) := by
    have hrhs_eq : (n : ℝ) * (β * (s / (v + s))) = (β * lam) / (v + s) := by
      dsimp [lam]; ring
    have hlhs_eq : (β / (v_hi + Λ / (n : ℝ))) * lam = (β * lam) / (v_hi + Λ / (n : ℝ)) := by
      ring
    rw [hlhs_eq, hrhs_eq]
    exact div_le_div_of_nonneg_left (by positivity) hw_pos hw_le_hi
  have hden_pos : 0 < ι / M + β / (v_hi + Λ / (n : ℝ)) :=
    add_pos_of_pos_of_nonneg (div_pos hι_pos hM_pos) (div_nonneg hβ_nn hw_hi_pos.le)
  have hlam_cap : lam ≤ E / (ι / M + β / (v_hi + Λ / (n : ℝ))) := by
    rw [le_div_iff₀ hden_pos]
    linarith
  refine ⟨hE_nn, hd_cap, hlam_cap, fun hE0 => ?_⟩
  rw [hE0, zero_div] at hd_cap
  rw [hE0, zero_div] at hlam_cap
  exact ⟨le_antisymm hd_cap hd_nn, le_antisymm hlam_cap (by positivity)⟩

/-! ## 2. Global `J`-step staircase domination test (`Subsection dc:checking`) -/

/-- Evaluation of the degree-4 polynomial `P(z) = p₀ + p₁ z + p₂ z^2 + p₃ z^3 + p₄ z^4`. -/
def quarticPolyEval (p₀ p₁ p₂ p₃ p₄ z : ℝ) : ℝ :=
  p₀ + p₁ * z + p₂ * z ^ 2 + p₃ * z ^ 3 + p₄ * z ^ 4

/-- **Global `J`-step staircase domination criterion (`eq. dc:global-tests`,
`main.tex` lines 1341–1353):**
if `0 < c`, `0 ≤ R₀`, `P(z) + 1 ≥ 0` on `[0, ∞)`, `P(z) - j R₀ ≥ 0` on
`[-(j + 1) c, -j c]` for every `0 ≤ j < J`, and `P(z) + R₀ z / c ≥ 0` on `(-∞, -J c]`,
then `P(z) ≥ -1_{z > 0} + R₀ max(0, ⌊-z / c⌋)` for every real `z` (including `z = 0`
and all integer step knots). -/
theorem quartic_dominates_staircase_of_step_intervals
    {p₀ p₁ p₂ p₃ p₄ c R₀ : ℝ} (hc : 0 < c) (hR₀ : 0 ≤ R₀) (J : ℕ)
    (hpos : ∀ z : ℝ, 0 ≤ z → 0 ≤ quarticPolyEval p₀ p₁ p₂ p₃ p₄ z + 1)
    (hsteps : ∀ j : ℕ, j < J → ∀ z : ℝ,
      -((j + 1 : ℕ) : ℝ) * c ≤ z ∧ z ≤ -(j : ℝ) * c →
        0 ≤ quarticPolyEval p₀ p₁ p₂ p₃ p₄ z - (j : ℝ) * R₀)
    (hray : ∀ z : ℝ, z ≤ -(J : ℝ) * c →
      0 ≤ quarticPolyEval p₀ p₁ p₂ p₃ p₄ z + R₀ * z / c) :
    ∀ z : ℝ,
      -(if 0 < z then (1 : ℝ) else 0) + incomingFloorReward c R₀ z ≤
        quarticPolyEval p₀ p₁ p₂ p₃ p₄ z := by
  intro z
  by_cases hz_pos : 0 < z
  · have hdiv_neg : -z / c < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hz_pos) hc
    have hfl_le : (Int.floor (-z / c) : ℝ) ≤ 0 := (Int.floor_le _).trans hdiv_neg.le
    simp only [incomingFloorReward, max_eq_left hfl_le, mul_zero, ite_eq_left hz_pos, add_zero]
    linarith [hpos z hz_pos.le]
  · have hz_le : z ≤ 0 := not_lt.mp hz_pos
    simp only [ite_eq_right hz_pos, neg_zero, zero_add]
    by_cases hz_ray : z ≤ -(J : ℝ) * c
    · have hx_nn : 0 ≤ -z / c := div_nonneg (neg_nonneg.mpr hz_le) hc.le
      have hfl_le : max 0 (Int.floor (-z / c) : ℝ) ≤ -z / c := max_le hx_nn (Int.floor_le _)
      have hrew : incomingFloorReward c R₀ z ≤ -(R₀ * z / c) := by
        calc
          incomingFloorReward c R₀ z ≤ R₀ * (-z / c) :=
            mul_le_mul_of_nonneg_left hfl_le hR₀
          _ = -(R₀ * z / c) := by ring
      linarith [hray z hz_ray]
    · have hz_gt : -(J : ℝ) * c < z := lt_of_not_ge hz_ray
      set x : ℝ := -z / c
      have hx_nn : 0 ≤ x := div_nonneg (neg_nonneg.mpr hz_le) hc.le
      have hx_lt_J : x < (J : ℝ) := by
        dsimp [x]
        rw [div_lt_iff₀ hc]
        linarith
      set j : ℕ := Nat.floor x
      have hj_le_x : (j : ℝ) ≤ x := Nat.floor_le hx_nn
      have hx_lt_j1 : x < (j : ℝ) + 1 := Nat.lt_floor_add_one x
      have hj_lt_J : j < J := (Nat.cast_lt (α := ℝ)).mp (hj_le_x.trans_lt hx_lt_J)
      have hz_mem : -((j + 1 : ℕ) : ℝ) * c ≤ z ∧ z ≤ -(j : ℝ) * c := by
        have h1 : x ≤ ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
        dsimp [x] at hj_le_x h1
        rw [le_div_iff₀ hc] at hj_le_x
        rw [div_le_iff₀ hc] at h1
        exact ⟨by linarith, by linarith⟩
      have hint_fl : Int.floor x = (j : ℤ) := by
        rw [Int.floor_eq_iff]
        exact ⟨by exact_mod_cast hj_le_x, by exact_mod_cast hx_lt_j1⟩
      unfold incomingFloorReward
      change R₀ * max 0 (Int.floor x : ℝ) ≤ _
      rw [hint_fl, Int.cast_natCast, max_eq_right (Nat.cast_nonneg j)]
      linarith [hsteps j hj_lt_J z hz_mem]

/-! ## 3. Four-endpoint moment comparison (`Theorem dc:finite-test32`) -/

/-- Concave (or affine, `a = 0`) quadratic minimum on a closed interval `[x₁, x₂]` occurs
at one of the two endpoints. -/
theorem concave_quadratic_ge_min_endpoints {a b c x₁ x₂ x : ℝ}
    (ha : a ≤ 0) (hx : x ∈ Icc x₁ x₂) :
    min (a * x₁ ^ 2 + b * x₁ + c) (a * x₂ ^ 2 + b * x₂ + c) ≤
      a * x ^ 2 + b * x + c := by
  by_cases h12 : x₁ = x₂
  · subst h12
    have hxeq : x = x₁ := le_antisymm hx.2 hx.1
    subst hxeq
    exact min_le_left _ _
  · have hx_lt : x₁ < x₂ := lt_of_le_of_ne (hx.1.trans hx.2) h12
    set τ : ℝ := (x - x₁) / (x₂ - x₁)
    have hτ_nn : 0 ≤ τ := div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hx_lt).le
    have h1τ_nn : 0 ≤ 1 - τ := by
      dsimp [τ]
      rw [sub_nonneg, div_le_one (sub_pos.mpr hx_lt)]
      linarith [hx.2]
    have hx_conv : x = (1 - τ) * x₁ + τ * x₂ := by
      dsimp [τ]
      field_simp [(sub_pos.mpr hx_lt).ne']
      ring
    set y₁ : ℝ := a * x₁ ^ 2 + b * x₁ + c
    set y₂ : ℝ := a * x₂ ^ 2 + b * x₂ + c
    have hconc :
        (1 - τ) * y₁ + τ * y₂ ≤ a * x ^ 2 + b * x + c := by
      rw [hx_conv]
      have hid :
          a * ((1 - τ) * x₁ + τ * x₂) ^ 2 + b * ((1 - τ) * x₁ + τ * x₂) + c -
              ((1 - τ) * y₁ + τ * y₂) =
            (-a) * τ * (1 - τ) * (x₂ - x₁) ^ 2 := by
        dsimp [y₁, y₂]
        ring
      have hnn : 0 ≤ (-a) * τ * (1 - τ) * (x₂ - x₁) ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (neg_nonneg.mpr ha) hτ_nn) h1τ_nn) (sq_nonneg _)
      linarith
    have hmin : min y₁ y₂ ≤ (1 - τ) * y₁ + τ * y₂ := by
      have hm1 := mul_le_mul_of_nonneg_left (min_le_left y₁ y₂) h1τ_nn
      have hm2 := mul_le_mul_of_nonneg_left (min_le_right y₁ y₂) hτ_nn
      linarith
    exact hmin.trans hconc

/-- Exact convexity upper bound `(1 + z) √(1 + z) - 1 ≤ (3 / 2) z + (3 / 8) z^2` for `0 ≤ z`
(`main.tex`, lines 1241–1247). -/
theorem one_add_mul_sqrt_sub_one_le {z : ℝ} (hz : 0 ≤ z) :
    (1 + z) * Real.sqrt (1 + z) - 1 ≤ (3 / 2 : ℝ) * z + (3 / 8 : ℝ) * z ^ 2 := by
  have h1z : 0 ≤ 1 + z := by linarith
  have hlhs_nn : 0 ≤ (1 + z) * Real.sqrt (1 + z) := mul_nonneg h1z (Real.sqrt_nonneg _)
  have hrhs_pos : 0 < 1 + (3 / 2 : ℝ) * z + (3 / 8 : ℝ) * z ^ 2 := by positivity
  have hsq_lhs : ((1 + z) * Real.sqrt (1 + z)) ^ 2 = (1 + z) ^ 3 := by
    rw [mul_pow, Real.sq_sqrt h1z]
    ring
  have hdiff :
      (1 + (3 / 2 : ℝ) * z + (3 / 8 : ℝ) * z ^ 2) ^ 2 -
          ((1 + z) * Real.sqrt (1 + z)) ^ 2 =
        (1 / 8 : ℝ) * z ^ 3 + (9 / 64 : ℝ) * z ^ 4 := by
    rw [hsq_lhs]
    ring
  have hdiff_nn : 0 ≤ (1 / 8 : ℝ) * z ^ 3 + (9 / 64 : ℝ) * z ^ 4 := by positivity
  nlinarith

/-- **Equation `dc:cube-lower` (`main.tex`, lines 1236–1248)** on actual `StandardizedLaw P`
with zero division by `s₀`, `s₁`, or `s`: for `0 < n` and `0 ≤ T`,
`T (ρ(P) - ρ_B(p)) ≥ (T / w^(3/2)) * (G_num - s * ((3/2)(1 - 2v) + 3 (1 - 2v) (n s) / (8 n v)))`. -/
theorem target_mul_rho_sub_rhoB_ge
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {n : ℕ} (hn : 0 < n)
    {T : ℝ} (hT : 0 ≤ T) :
    let p := (P (Set.Ioi 0) : ℝ)
    let q := 1 - p
    let v := p * q
    let s₀ := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
    let s₁ := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
    let μ₀ := ∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P
    let μ₁ := ∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P
    let s := Mixture.signNoiseBudget P
    let w := Mixture.signTotalVariance P
    let G_num := 3 * v * (s₀ + s₁) - q * μ₀ + p * μ₁
    (T / (w * Real.sqrt w)) *
        (G_num - s * ((3 / 2 : ℝ) * (1 - 2 * v) +
          3 * (1 - 2 * v) * ((n : ℝ) * s) / (8 * (n : ℝ) * v))) ≤
      T * (thirdAbsoluteMoment P - rhoB p) := by
  dsimp only
  have hw_part : (P (Set.Ioi 0)ᶜ : ℝ) + (P (Set.Ioi 0) : ℝ) = 1 := by
    exact_mod_cast Mixture.partition_masses_add P (Set.Ioi 0) measurableSet_Ioi
  set p : ℝ := (P (Set.Ioi 0) : ℝ)
  set q : ℝ := 1 - p
  have hqc : (P (Set.Ioi 0)ᶜ : ℝ) = q := by dsimp [q]; linarith
  have hp_mem : p ∈ Ioo (0 : ℝ) 1 := by
    dsimp [p]
    rw [probMeasure_coe_eq_measureReal]
    exact hP.real_positive_weight_mem_Ioo
  set v : ℝ := p * q
  have hv_pos : 0 < v := mul_one_sub_pos_of_mem_Ioo hp_mem
  have hv_sqrt : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv_pos
  set s : ℝ := Mixture.signNoiseBudget P
  have hs_nn : 0 ≤ s := Mixture.signNoiseBudget_nonneg P
  set w : ℝ := Mixture.signTotalVariance P
  have hw_eq : w = v + s := by
    dsimp [w]
    unfold Mixture.signTotalVariance
    dsimp [v, q, s, p]
    rw [hqc]
  have hw_pos : 0 < w := by rw [hw_eq]; positivity
  have hw_sqrt : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw_pos
  set s₀ : ℝ := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
  set s₁ : ℝ := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
  set μ₀ : ℝ := ∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P
  set μ₁ : ℝ := ∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P
  set G_num : ℝ := 3 * v * (s₀ + s₁) - q * μ₀ + p * μ₁
  have hrho_eq : thirdAbsoluteMoment P = (v * (1 - 2 * v) + G_num) / (w * Real.sqrt w) := by
    have h := Mixture.thirdAbsoluteMoment_eq_noise_formula hP
    dsimp only at h
    rw [hqc] at h
    have hw_pow : Real.sqrt w ^ 3 = w * Real.sqrt w := by
      calc
        Real.sqrt w ^ 3 = Real.sqrt w ^ 2 * Real.sqrt w := by ring
        _ = w * Real.sqrt w := by rw [Real.sq_sqrt hw_pos.le]
    rw [h, hw_pow]
    dsimp [v, G_num, p, s₀, s₁, μ₀, μ₁]
    ring
  set z : ℝ := s / v
  have hz_nn : 0 ≤ z := div_nonneg hs_nn hv_pos.le
  have h1z_eq : 1 + z = w / v := by
    rw [hw_eq]
    dsimp [z]
    field_simp [hv_pos.ne']
  have hw_ratio : (w * Real.sqrt w) / Real.sqrt v = v * ((1 + z) * Real.sqrt (1 + z)) := by
    rw [h1z_eq, Real.sqrt_div hw_pos.le]
    field_simp [hv_pos.ne', hv_sqrt.ne']
  have hrhoB_eq : rhoB p = v * (1 - 2 * v) * ((1 + z) * Real.sqrt (1 + z)) / (w * Real.sqrt w) := by
    unfold rhoB
    change (1 - 2 * p * q) / Real.sqrt v = _
    have h2pq : 1 - 2 * p * q = 1 - 2 * v := by dsimp [v]; ring
    rw [h2pq, eq_div_iff (mul_pos hw_pos hw_sqrt).ne', div_mul_eq_mul_div, mul_div_assoc, hw_ratio]
    ring
  have h12v_pos : 0 < 1 - 2 * v := by
    dsimp [v, q]
    linarith [one_sub_two_mul_self_sub_pos p]
  have htaylor := one_add_mul_sqrt_sub_one_le hz_nn
  have hprod_le :
      v * (1 - 2 * v) * ((1 + z) * Real.sqrt (1 + z) - 1) ≤
        s * ((3 / 2 : ℝ) * (1 - 2 * v) +
          3 * (1 - 2 * v) * ((n : ℝ) * s) / (8 * (n : ℝ) * v)) := by
    have hm := mul_le_mul_of_nonneg_left htaylor (mul_pos hv_pos h12v_pos).le
    refine hm.trans_eq ?_
    have hnR_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    dsimp [z]
    field_simp [hv_pos.ne', hnR_ne]
  rw [hrho_eq, hrhoB_eq]
  have hdiff_eq :
      T * ((v * (1 - 2 * v) + G_num) / (w * Real.sqrt w) -
          v * (1 - 2 * v) * ((1 + z) * Real.sqrt (1 + z)) / (w * Real.sqrt w)) =
        (T / (w * Real.sqrt w)) *
          (G_num - v * (1 - 2 * v) * ((1 + z) * Real.sqrt (1 + z) - 1)) := by
    field_simp [(mul_pos hw_pos hw_sqrt).ne']
    ring
  rw [hdiff_eq]
  apply mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hT (by positivity))

/-- Shifted quartic moment functional `∑_{j=0}^4 p_j ∑_{i=0}^j C(j, i) (-u)^(j - i) M_i`
with `M₀ = 1` and `M₁ = 0` (`main.tex`, eq. 1284). -/
def quarticShiftedMoments (p₀ p₁ p₂ p₃ p₄ u M₂ M₃ M₄ : ℝ) : ℝ :=
  p₀ + p₁ * (-u) + p₂ * ((-u) ^ 2 + M₂) +
    p₃ * ((-u) ^ 3 + 3 * (-u) * M₂ + M₃) +
    p₄ * ((-u) ^ 4 + 6 * (-u) ^ 2 * M₂ + 4 * (-u) * M₃ + M₄)

/-- Exact identity matching `quarticShiftedMoments` with the double binomial sum in
`main.tex` eq. 1284 (`M₀ = 1`, `M₁ = 0`). -/
theorem quarticShiftedMoments_eq_double_sum (p₀ p₁ p₂ p₃ p₄ u M₂ M₃ M₄ : ℝ) :
    let p_coeff : ℕ → ℝ := fun j =>
      match j with | 0 => p₀ | 1 => p₁ | 2 => p₂ | 3 => p₃ | 4 => p₄ | _ => 0
    let M_seq : ℕ → ℝ := fun i =>
      match i with | 0 => 1 | 1 => 0 | 2 => M₂ | 3 => M₃ | 4 => M₄ | _ => 0
    (∑ j ∈ Finset.range 5, p_coeff j *
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (-u) ^ (j - i) * M_seq i) =
      quarticShiftedMoments p₀ p₁ p₂ p₃ p₄ u M₂ M₃ M₄ := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]
  unfold quarticShiftedMoments
  ring

theorem quarticShiftedMoments_mono_fourth
    {p₀ p₁ p₂ p₃ p₄ u M₂ M₃ M₄ M₄' : ℝ} (hp₄ : 0 ≤ p₄) (hM : M₄ ≤ M₄') :
    quarticShiftedMoments p₀ p₁ p₂ p₃ p₄ u M₂ M₃ M₄ ≤
      quarticShiftedMoments p₀ p₁ p₂ p₃ p₄ u M₂ M₃ M₄' := by
  have hdiff :
      quarticShiftedMoments p₀ p₁ p₂ p₃ p₄ u M₂ M₃ M₄' -
          quarticShiftedMoments p₀ p₁ p₂ p₃ p₄ u M₂ M₃ M₄ =
        p₄ * (M₄' - M₄) := by
    unfold quarticShiftedMoments
    ring
  have hnn : 0 ≤ p₄ * (M₄' - M₄) := mul_nonneg hp₄ (sub_nonneg.mpr hM)
  linarith

/-- Pointwise expansion of `quarticPolyEval (w - u)` around `-u`, isolating the linear `w` term. -/
theorem quarticPolyEval_sub_eq_shifted (p₀ p₁ p₂ p₃ p₄ w u : ℝ) :
    quarticPolyEval p₀ p₁ p₂ p₃ p₄ (w - u) =
      quarticShiftedMoments p₀ p₁ p₂ p₃ p₄ u (w ^ 2) (w ^ 3) (w ^ 4) +
        (p₁ + 2 * p₂ * (-u) + 3 * p₃ * (-u) ^ 2 + 4 * p₄ * (-u) ^ 3) * w := by
  unfold quarticPolyEval quarticShiftedMoments
  ring

/-- Gate expression in **Theorem `dc:finite-test32`** (`main.tex`, eq. `dc:gate`, lines 1281–1285). -/
def endpointGateValue
    (n : ℕ) (g f₀ v₀ p₀ p₁ p₂ p₃ p₄ p u V γ J₄ G lam b χ : ℝ) : ℝ :=
  let v := p * (1 - p)
  let t := V * lam
  g + f₀ * u + v₀ * lam +
    (χ * lam / (n : ℝ)) *
      (G - (3 / 2 : ℝ) * (1 - 2 * v) - 3 * (1 - 2 * v) * lam / (8 * (n : ℝ) * v)) -
    b * quarticShiftedMoments p₀ p₁ p₂ p₃ p₄ u t (γ * t) (J₄ * t + 3 * t ^ 2)

/-- **Redundancy of the `γ = 0, J₄ = 0` row in 48/24-test certificates (`main.tex`, lines 1326–1332):**
for `0 ≤ A`, `0 ≤ d`, `0 ≤ b`, `0 ≤ p₄`, `0 ≤ V`, `0 ≤ lam`, and either class sign `σ ∈ {-1, 1}`,
`(A + d) F(0) - (d F(-A) + A F(d)) = b p₄ (V lam) A d (A + d) ≥ 0`, so strict positivity at the
two support endpoints `-A` and `d` implies strict positivity at the redundant middle row `(0, 0)`. -/
theorem middle_row_48_from_32_endpoints
    (n : ℕ) (g f₀ v₀ p₀ p₁ p₂ p₃ p₄ p u V G₀ σ A d lam b χ : ℝ)
    (hA : 0 ≤ A) (hd : 0 ≤ d) (hb : 0 ≤ b) (hp₄ : 0 ≤ p₄)
    (hV : 0 ≤ V) (hlam : 0 ≤ lam)
    (hleft : 0 < endpointGateValue n g f₀ v₀ p₀ p₁ p₂ p₃ p₄ p u V
      (-A) ((-A) ^ 2) (G₀ + σ * (-A)) lam b χ)
    (hright : 0 < endpointGateValue n g f₀ v₀ p₀ p₁ p₂ p₃ p₄ p u V
      d (d ^ 2) (G₀ + σ * d) lam b χ) :
    (A + d) * endpointGateValue n g f₀ v₀ p₀ p₁ p₂ p₃ p₄ p u V 0 0 G₀ lam b χ -
        (d * endpointGateValue n g f₀ v₀ p₀ p₁ p₂ p₃ p₄ p u V
          (-A) ((-A) ^ 2) (G₀ + σ * (-A)) lam b χ +
          A * endpointGateValue n g f₀ v₀ p₀ p₁ p₂ p₃ p₄ p u V
            d (d ^ 2) (G₀ + σ * d) lam b χ) =
      b * p₄ * (V * lam) * A * d * (A + d) ∧
      0 < endpointGateValue n g f₀ v₀ p₀ p₁ p₂ p₃ p₄ p u V 0 0 G₀ lam b χ := by
  have hid :
      (A + d) * endpointGateValue n g f₀ v₀ p₀ p₁ p₂ p₃ p₄ p u V 0 0 G₀ lam b χ -
        (d * endpointGateValue n g f₀ v₀ p₀ p₁ p₂ p₃ p₄ p u V
          (-A) ((-A) ^ 2) (G₀ + σ * (-A)) lam b χ +
          A * endpointGateValue n g f₀ v₀ p₀ p₁ p₂ p₃ p₄ p u V
            d (d ^ 2) (G₀ + σ * d) lam b χ) =
      b * p₄ * (V * lam) * A * d * (A + d) := by
    unfold endpointGateValue quarticShiftedMoments
    ring
  refine ⟨hid, ?_⟩
  by_cases hAd : A + d = 0
  · have hA0 : A = 0 := by linarith
    subst hA0
    simpa using hleft
  · have hAd_pos : 0 < A + d := lt_of_le_of_ne (add_nonneg hA hd) (Ne.symm hAd)
    have hrhs_nn : 0 ≤ b * p₄ * (V * lam) * A * d * (A + d) := by positivity
    have hcomb_pos :
        0 < d * endpointGateValue n g f₀ v₀ p₀ p₁ p₂ p₃ p₄ p u V
            (-A) ((-A) ^ 2) (G₀ + σ * (-A)) lam b χ +
          A * endpointGateValue n g f₀ v₀ p₀ p₁ p₂ p₃ p₄ p u V
            d (d ^ 2) (G₀ + σ * d) lam b χ := by
      rcases eq_or_lt_of_le hA with rfl | hA_pos
      · have hd_pos : 0 < d := by linarith
        nlinarith [mul_pos hd_pos hleft]
      · nlinarith [mul_pos hA_pos hright, mul_nonneg hd hleft.le]
    have hprod_pos :
        0 < (A + d) * endpointGateValue n g f₀ v₀ p₀ p₁ p₂ p₃ p₄ p u V 0 0 G₀ lam b χ := by
      linarith
    exact (mul_pos_iff_of_pos_left hAd_pos).mp hprod_pos

private theorem exists_gamma_on_support
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {L R : ℝ}
    (hL : 0 ≤ L) (hR : 0 ≤ R) (hbdd : ∀ᵐ x ∂ν, -L ≤ x ∧ x ≤ R) :
    let s := ∫ x : ℝ, x ^ 2 ∂ν
    let μ := ∫ x : ℝ, x ^ 3 ∂ν
    ∃ γ ∈ Icc (-L) R, μ = γ * s := by
  dsimp only
  set M : ℝ := max L R
  have habs : ∀ᵐ x ∂ν, |x| ≤ M := by
    filter_upwards [hbdd] with x hx
    exact abs_le.mpr ⟨by linarith [le_max_left L R, hx.1], hx.2.trans (le_max_right L R)⟩
  have hint2 : Integrable (fun x : ℝ => x ^ 2) ν := by
    refine (integrable_const (M ^ 2)).mono' (measurable_id.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [habs] with x hx
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hint3 : Integrable (fun x : ℝ => x ^ 3) ν := by
    refine (integrable_const (M ^ 3)).mono' (measurable_id.pow_const 3).aestronglyMeasurable ?_
    filter_upwards [habs] with x hx
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 3
  set s : ℝ := ∫ x : ℝ, x ^ 2 ∂ν
  set μ : ℝ := ∫ x : ℝ, x ^ 3 ∂ν
  have hs_nn : 0 ≤ s := integral_nonneg fun x => sq_nonneg x
  have hlo : -L * s ≤ μ := by
    have hae : ∀ᵐ x ∂ν, 0 ≤ (x + L) * x ^ 2 := by
      filter_upwards [hbdd] with x hx
      exact mul_nonneg (by linarith [hx.1]) (sq_nonneg x)
    have hnn := integral_nonneg_of_ae hae
    have hexp : (fun x : ℝ => (x + L) * x ^ 2) = fun x : ℝ => x ^ 3 + L * x ^ 2 := by
      funext x; ring
    rw [hexp, integral_add hint3 (hint2.const_mul L), integral_const_mul] at hnn
    dsimp [s, μ] at hnn ⊢
    linarith
  have hhi : μ ≤ R * s := by
    have hae : ∀ᵐ x ∂ν, 0 ≤ (R - x) * x ^ 2 := by
      filter_upwards [hbdd] with x hx
      exact mul_nonneg (by linarith [hx.2]) (sq_nonneg x)
    have hnn := integral_nonneg_of_ae hae
    have hexp : (fun x : ℝ => (R - x) * x ^ 2) = fun x : ℝ => R * x ^ 2 - x ^ 3 := by
      funext x; ring
    rw [hexp, integral_sub (hint2.const_mul R) hint3, integral_const_mul] at hnn
    dsimp [s, μ] at hnn ⊢
    linarith
  rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
  · refine ⟨-L, ⟨le_rfl, by linarith⟩, ?_⟩
    rw [← hs0] at hlo hhi ⊢
    linarith
  · refine ⟨μ / s, ⟨(le_div_iff₀ hs_pos).mpr hlo, (div_le_iff₀ hs_pos).mpr hhi⟩, ?_⟩
    exact (div_mul_cancel₀ μ hs_pos.ne').symm

/-- Coupled-count staircase plus quartic-moment relaxation on an actual `StandardizedLaw P`
whose sign noises lie in `[-A₀, a₀]` and `[-a₁, A₁]` with `a₀ + a₁ ≤ d₀` (`main.tex`,
lines 1183–1226). -/
theorem quartic_coupled_discrepancy_le
    (P : ProbabilityMeasure ℝ) (hP : StandardizedLaw P)
    {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    {a₀ a₁ d₀ A₀ A₁ c R₀ p₀ p₁ p₂ p₃ p₄ u : ℝ}
    (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (hinward : a₀ + a₁ ≤ d₀)
    (hd₀_A₀ : d₀ ≤ A₀) (hd₀_A₁ : d₀ ≤ A₁)
    (hB₀ : ∀ᵐ x ∂Mixture.negativeSignNoise P, -A₀ ≤ x ∧ x ≤ a₀)
    (hB₁ : ∀ᵐ x ∂Mixture.positiveSignNoise P, -a₁ ≤ x ∧ x ≤ A₁)
    (hc : 0 < c) (hgap : c ≤ 1 - d₀) (hR₀ : 0 ≤ R₀)
    (hratio : ∀ j, k < j → j ≤ n →
      Mixture.signCountMass P n j ≤ R₀ * Mixture.signCountMass P n k)
    (hp₄ : 0 ≤ p₄)
    (hdom : ∀ z : ℝ,
      -(if 0 < z then (1 : ℝ) else 0) + incomingFloorReward c R₀ z ≤
        quarticPolyEval p₀ p₁ p₂ p₃ p₄ z) :
    let s₀ := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
    let s₁ := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
    let μ₀ := ∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P
    let μ₁ := ∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P
    let t_act := (n - k : ℕ) * s₀ + (k : ℝ) * s₁
    (closedCDF (normalizedSumLaw P n) (Mixture.signPhaseThreshold P n k u) -
        Mixture.signCountCDF P n k) / Mixture.signCountMass P n k ≤
      quarticShiftedMoments p₀ p₁ p₂ p₃ p₄ u t_act
        ((n - k : ℕ) * μ₀ + (k : ℝ) * μ₁)
        ((n - k : ℕ) * ((d₀ - A₀) * μ₀ + A₀ * d₀ * s₀) +
          (k : ℝ) * ((A₁ - d₀) * μ₁ + A₁ * d₀ * s₁) + 3 * t_act ^ 2) := by
  dsimp only
  have hd₀_nn : 0 ≤ d₀ := (add_nonneg ha₀ ha₁).trans hinward
  have hA₀_nn : 0 ≤ A₀ := hd₀_nn.trans hd₀_A₀
  have hA₁_nn : 0 ≤ A₁ := hd₀_nn.trans hd₀_A₁
  have hB₀_enl : ∀ᵐ x ∂Mixture.negativeSignNoise P, -A₀ ≤ x ∧ x ≤ d₀ := by
    filter_upwards [hB₀] with x hx
    exact ⟨hx.1, hx.2.trans (by linarith)⟩
  have hB₁_enl : ∀ᵐ x ∂Mixture.positiveSignNoise P, -d₀ ≤ x ∧ x ≤ A₁ := by
    filter_upwards [hB₁] with x hx
    exact ⟨by linarith [hx.1], hx.2⟩
  set ν₀ := Mixture.negativeSignNoise P
  set ν₁ := Mixture.positiveSignNoise P
  set μ_pair := Mixture.pairedNoiseLaw ν₀ ν₁ n
  let W : (Fin n → ℝ × ℝ) → ℝ := fun ω =>
    commonNoiseSum n k (fun i => (ω i).1) (fun i => (ω i).2)
  have hπ_pos : 0 < Mixture.signCountMass P n k := by
    unfold Mixture.signCountMass
    exact Mixture.sign_binomialWeight_pos hP n k hk
  have hstair := Mixture.original_iid_closedDiscrepancy_le_staircase P (Set.Ioi 0)
    measurableSet_Ioi (Mixture.signCenter P) (Mixture.signGap P) (Mixture.signGap_pos hP)
    n k a₀ a₁ d₀ c R₀ u hk hc hinward hgap hπ_pos hR₀ hratio
    (Mixture.signNoises_integrable hP).1 (Mixture.signNoises_integrable hP).2
    (by filter_upwards [hB₀] with x hx; exact hx.2)
    (by filter_upwards [hB₁] with x hx; exact hx.1)
  dsimp only at hstair
  rw [← closedCDF_normalizedSumLaw_raw P n hn,
    Mixture.sign_normalized_threshold hP n hn] at hstair
  change (closedCDF (normalizedSumLaw P n) (Mixture.signPhaseThreshold P n k u) -
      Mixture.signCountCDF P n k) / Mixture.signCountMass P n k ≤
    ∫ ω, -(if 0 < W ω - u then (1 : ℝ) else 0) + incomingFloorReward c R₀ (W ω - u) ∂μ_pair at hstair
  set A_max : ℝ := max A₀ A₁
  have hA_max_nn : 0 ≤ A_max := hA₀_nn.trans (le_max_left _ _)
  have habs₀ : ∀ᵐ x ∂ν₀, |x| ≤ A_max := by
    filter_upwards [hB₀_enl] with x hx
    exact abs_le.mpr ⟨by linarith [le_max_left A₀ A₁, hx.1],
      (hx.2.trans hd₀_A₀).trans (le_max_left A₀ A₁)⟩
  have habs₁ : ∀ᵐ x ∂ν₁, |x| ≤ A_max := by
    filter_upwards [hB₁_enl] with x hx
    exact abs_le.mpr ⟨by linarith [hd₀_A₁, le_max_right A₀ A₁, hx.1],
      hx.2.trans (le_max_right A₀ A₁)⟩
  obtain ⟨hW_int, hW1, hW2, hW3, hW4⟩ :=
    commonNoiseSum_moments_up_to_four ν₀ ν₁ hA_max_nn habs₀ habs₁
      (Mixture.signNoises_centered hP).1 (Mixture.signNoises_centered hP).2 n k hk
  set s₀ : ℝ := ∫ x : ℝ, x ^ 2 ∂ν₀
  set s₁ : ℝ := ∫ x : ℝ, x ^ 2 ∂ν₁
  set μ₀ : ℝ := ∫ x : ℝ, x ^ 3 ∂ν₀
  set μ₁ : ℝ := ∫ x : ℝ, x ^ 3 ∂ν₁
  set m₄₀ : ℝ := ∫ x : ℝ, x ^ 4 ∂ν₀
  set m₄₁ : ℝ := ∫ x : ℝ, x ^ 4 ∂ν₁
  set t_act : ℝ := (n - k : ℕ) * s₀ + (k : ℝ) * s₁
  have hW_meas : Measurable W :=
    measurable_commonNoiseSum
      (fun i => measurable_fst.comp (measurable_pi_apply i))
      (fun i => measurable_snd.comp (measurable_pi_apply i)) k
  have hstair_int :
      Integrable (fun ω => -(if 0 < W ω - u then (1 : ℝ) else 0) +
        incomingFloorReward c R₀ (W ω - u)) μ_pair := by
    have h1 : Integrable (fun ω => -(if 0 < W ω - u then (1 : ℝ) else 0)) μ_pair := by
      refine (integrable_const (1 : ℝ)).mono'
        (Measurable.ite (measurableSet_lt measurable_const (hW_meas.sub_const u))
          measurable_const measurable_const).neg.aestronglyMeasurable ?_
      exact Filter.Eventually.of_forall fun ω => by split <;> norm_num
    have h2 : Integrable (fun ω => incomingFloorReward c R₀ (W ω - u)) μ_pair := by
      set B_fl : ℝ := R₀ * (((n : ℝ) * A_max + |u|) / c + 1)
      refine (integrable_const B_fl).mono' ?_ ?_
      · unfold incomingFloorReward
        exact (measurable_const.mul (measurable_const.max
          (measurable_from_top.comp (Int.measurable_floor.comp
            ((hW_meas.sub_const u).neg.div_const c))))).aestronglyMeasurable
      · have hW_bdd : ∀ᵐ ω ∂μ_pair, |W ω| ≤ (n : ℝ) * A_max := by
          have hpair_bdd : ∀ i : Fin n, ∀ᵐ ω ∂μ_pair,
              |(if i.val < k then (ω i).2 else (ω i).1)| ≤ A_max := fun i => by
            split
            · exact Mixture.ae_pairedNoiseLaw_snd ν₀ ν₁ n i habs₁
            · exact Mixture.ae_pairedNoiseLaw_fst ν₀ ν₁ n i habs₀
          have hall : ∀ᵐ ω ∂μ_pair, ∀ i : Fin n,
              |(if i.val < k then (ω i).2 else (ω i).1)| ≤ A_max :=
            Filter.eventually_all.mpr hpair_bdd
          filter_upwards [hall] with ω hω
          dsimp [W]
          unfold commonNoiseSum
          calc
            |∑ i : Fin n, if i.val < k then (ω i).2 else (ω i).1| ≤
                ∑ i : Fin n, |if i.val < k then (ω i).2 else (ω i).1| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _i : Fin n, A_max := Finset.sum_le_sum fun i _ => hω i
            _ = (n : ℝ) * A_max := by simp
        filter_upwards [hW_bdd] with ω hω
        unfold incomingFloorReward
        have hnn : 0 ≤ R₀ * max 0 (Int.floor (-(W ω - u) / c) : ℝ) :=
          mul_nonneg hR₀ (le_max_left _ _)
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        apply mul_le_mul_of_nonneg_left _ hR₀
        have harg : -(W ω - u) / c ≤ ((n : ℝ) * A_max + |u|) / c := by
          apply div_le_div_of_nonneg_right _ hc.le
          linarith [neg_abs_le (W ω), le_abs_self u, hω]
        have hfl : (Int.floor (-(W ω - u) / c) : ℝ) ≤ ((n : ℝ) * A_max + |u|) / c :=
          (Int.floor_le _).trans harg
        exact max_le (by positivity) (by linarith)
    exact h1.add h2
  set c₀ := quarticShiftedMoments p₀ p₁ p₂ p₃ p₄ u 0 0 0
  set c₁ := p₁ + 2 * p₂ * (-u) + 3 * p₃ * (-u) ^ 2 + 4 * p₄ * (-u) ^ 3
  set c₂ := p₂ + 3 * p₃ * (-u) + 6 * p₄ * (-u) ^ 2
  set c₃ := p₃ + 4 * p₄ * (-u)
  have hi0 : Integrable (fun _ : Fin n → ℝ × ℝ => c₀) μ_pair := integrable_const c₀
  have hi1 : Integrable (fun ω => c₁ * W ω) μ_pair :=
    ((hW_int 1).congr (Filter.Eventually.of_forall fun ω => pow_one _)).const_mul c₁
  have hi2 : Integrable (fun ω => c₂ * W ω ^ 2) μ_pair := (hW_int 2).const_mul c₂
  have hi3 : Integrable (fun ω => c₃ * W ω ^ 3) μ_pair := (hW_int 3).const_mul c₃
  have hi4 : Integrable (fun ω => p₄ * W ω ^ 4) μ_pair := (hW_int 4).const_mul p₄
  have hi34 : Integrable (fun ω => c₃ * W ω ^ 3 + p₄ * W ω ^ 4) μ_pair := hi3.add hi4
  have hi234 : Integrable (fun ω => c₂ * W ω ^ 2 + (c₃ * W ω ^ 3 + p₄ * W ω ^ 4)) μ_pair :=
    hi2.add hi34
  have hi01 : Integrable (fun ω => c₀ + c₁ * W ω) μ_pair := hi0.add hi1
  have hexp : (fun ω => quarticPolyEval p₀ p₁ p₂ p₃ p₄ (W ω - u)) =
      fun ω => (c₀ + c₁ * W ω) + (c₂ * W ω ^ 2 + (c₃ * W ω ^ 3 + p₄ * W ω ^ 4)) := by
    funext ω
    dsimp [c₀, c₁, c₂, c₃]
    unfold quarticPolyEval quarticShiftedMoments
    ring
  have hpoly_int : Integrable (fun ω => quarticPolyEval p₀ p₁ p₂ p₃ p₄ (W ω - u)) μ_pair := by
    rw [hexp]
    exact hi01.add hi234
  have hQ_le_poly :
      (closedCDF (normalizedSumLaw P n) (Mixture.signPhaseThreshold P n k u) -
          Mixture.signCountCDF P n k) / Mixture.signCountMass P n k ≤
        ∫ ω, quarticPolyEval p₀ p₁ p₂ p₃ p₄ (W ω - u) ∂μ_pair :=
    hstair.trans (integral_mono hstair_int hpoly_int fun ω => hdom (W ω - u))
  have hpoly_eval_int :
      (∫ ω, quarticPolyEval p₀ p₁ p₂ p₃ p₄ (W ω - u) ∂μ_pair) =
        quarticShiftedMoments p₀ p₁ p₂ p₃ p₄ u t_act
          ((n - k : ℕ) * μ₀ + (k : ℝ) * μ₁)
          ((n - k : ℕ) * m₄₀ + (k : ℝ) * m₄₁ +
            3 * (t_act ^ 2 - (n - k : ℕ) * s₀ ^ 2 - (k : ℝ) * s₁ ^ 2)) := by
    have s_top := integral_add hi01 hi234
    have s_01 := integral_add hi0 hi1
    have s_234 := integral_add hi2 hi34
    have s_34 := integral_add hi3 hi4
    have hW1' : (∫ ω, W ω ∂μ_pair) = 0 := hW1
    have hW2' : (∫ ω, W ω ^ 2 ∂μ_pair) = t_act := hW2
    have hW3' : (∫ ω, W ω ^ 3 ∂μ_pair) = (n - k : ℕ) * μ₀ + (k : ℝ) * μ₁ := hW3
    have hW4' : (∫ ω, W ω ^ 4 ∂μ_pair) =
        (n - k : ℕ) * m₄₀ + (k : ℝ) * m₄₁ +
          3 * (t_act ^ 2 - (n - k : ℕ) * s₀ ^ 2 - (k : ℝ) * s₁ ^ 2) := hW4
    rw [hexp, s_top, s_01, s_234, s_34, integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      hW1', hW2', hW3', hW4']
    dsimp [c₀, c₁, c₂, c₃]
    unfold quarticShiftedMoments
    ring
  have hm₄₀_le : m₄₀ ≤ (d₀ - A₀) * μ₀ + A₀ * d₀ * s₀ := by
    have h := (centered_bounded_moments measurable_id (Mixture.signNoises_centered hP).1
      hA₀_nn hd₀_nn hB₀_enl).2.2.2.2.2.2
    simpa only [id_eq] using h
  have hm₄₁_le : m₄₁ ≤ (A₁ - d₀) * μ₁ + A₁ * d₀ * s₁ := by
    have h := (centered_bounded_moments measurable_id (Mixture.signNoises_centered hP).2
      hd₀_nn hA₁_nn hB₁_enl).2.2.2.2.2.2
    simp only [id_eq] at h
    change m₄₁ ≤ (A₁ - d₀) * μ₁ + d₀ * A₁ * s₁ at h
    linarith
  have hM₄_relax :
      (n - k : ℕ) * m₄₀ + (k : ℝ) * m₄₁ +
          3 * (t_act ^ 2 - (n - k : ℕ) * s₀ ^ 2 - (k : ℝ) * s₁ ^ 2) ≤
        (n - k : ℕ) * ((d₀ - A₀) * μ₀ + A₀ * d₀ * s₀) +
          (k : ℝ) * ((A₁ - d₀) * μ₁ + A₁ * d₀ * s₁) + 3 * t_act ^ 2 := by
    have hsq_nn : 0 ≤ (n - k : ℕ) * s₀ ^ 2 + (k : ℝ) * s₁ ^ 2 := by positivity
    have h1 := mul_le_mul_of_nonneg_left hm₄₀_le (Nat.cast_nonneg (n - k))
    have h2 := mul_le_mul_of_nonneg_left hm₄₁_le (Nat.cast_nonneg k)
    linarith
  rw [hpoly_eval_int] at hQ_le_poly
  exact hQ_le_poly.trans (quarticShiftedMoments_mono_fourth hp₄ hM₄_relax)

/-- Five-step concave/affine minimization of the coupled-count gate expression over
`b ∈ [b_lo, b_hi]`, `χ ∈ [χ_lo, χ_hi]`, `α ∈ [0, 1]`, `γ₀ ∈ [-A₀, d₀]`, `γ₁ ∈ [-d₀, A₁]`,
and `lam ∈ [L, U]` (`main.tex`, lines 1295–1324). -/
theorem endpoint_gate_32_concave_min
    {n : ℕ} (hn : 0 < n)
    {p d₀ A₀ A₁ p₀ p₁ p₂ p₃ p₄ g f₀ v₀ b_lo b_hi b_act χ_lo χ_hi χ_act
      L U lam V₀ V₁ α γ₀ γ₁ u : ℝ}
    (hp_mem : p ∈ Ioo (0 : ℝ) 1) (hp₄ : 0 ≤ p₄)
    (hV₀_nn : 0 ≤ V₀) (hV₁_nn : 0 ≤ V₁)
    (hb : 0 < b_lo ∧ b_lo ≤ b_act ∧ b_act ≤ b_hi)
    (hχ : 0 < χ_lo ∧ χ_lo ≤ χ_act ∧ χ_act ≤ χ_hi)
    (hlam : 0 ≤ L ∧ L ≤ lam ∧ lam ≤ U)
    (hα_mem : α ∈ Icc (0 : ℝ) 1)
    (hγ₀_mem : γ₀ ∈ Icc (-A₀) d₀)
    (hγ₁_mem : γ₁ ∈ Icc (-d₀) A₁)
    (hgate32 : ∀ lam_e ∈ ({L, U} : Set ℝ), ∀ b_e ∈ ({b_lo, b_hi} : Set ℝ),
      ∀ χ_e ∈ ({χ_lo, χ_hi} : Set ℝ),
        0 < endpointGateValue n g f₀ v₀ p₀ p₁ p₂ p₃ p₄ p u
            V₀ (-A₀) ((-A₀) ^ 2) (3 * p - (-A₀)) lam_e b_e χ_e ∧
          0 < endpointGateValue n g f₀ v₀ p₀ p₁ p₂ p₃ p₄ p u
            V₀ d₀ (d₀ ^ 2) (3 * p - d₀) lam_e b_e χ_e ∧
          0 < endpointGateValue n g f₀ v₀ p₀ p₁ p₂ p₃ p₄ p u
            V₁ A₁ (A₁ ^ 2) (3 * (1 - p) + A₁) lam_e b_e χ_e ∧
          0 < endpointGateValue n g f₀ v₀ p₀ p₁ p₂ p₃ p₄ p u
            V₁ (-d₀) ((-d₀) ^ 2) (3 * (1 - p) + (-d₀)) lam_e b_e χ_e) :
    let q := 1 - p
    let v := p * q
    let t_act := ((1 - α) * V₀ + α * V₁) * lam
    0 < g + f₀ * u + v₀ * lam +
      (χ_act * lam / (n : ℝ)) *
        (((1 - α) * (3 * p - γ₀) + α * (3 * q + γ₁)) -
          (3 / 2 : ℝ) * (1 - 2 * v) - 3 * (1 - 2 * v) * lam / (8 * (n : ℝ) * v)) -
      b_act * quarticShiftedMoments p₀ p₁ p₂ p₃ p₄ u t_act
        (((1 - α) * (γ₀ * V₀) + α * (γ₁ * V₁)) * lam)
        ((((1 - α) * (((d₀ - A₀) * γ₀ + A₀ * d₀) * V₀) +
          α * (((A₁ - d₀) * γ₁ + A₁ * d₀) * V₁)) * lam) + 3 * t_act ^ 2) := by
  dsimp only
  have hnR_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  set q : ℝ := 1 - p
  set v : ℝ := p * q
  set t_act : ℝ := ((1 - α) * V₀ + α * V₁) * lam
  set S_act := quarticShiftedMoments p₀ p₁ p₂ p₃ p₄ u t_act
    (((1 - α) * (γ₀ * V₀) + α * (γ₁ * V₁)) * lam)
    ((((1 - α) * (((d₀ - A₀) * γ₀ + A₀ * d₀) * V₀) +
      α * (((A₁ - d₀) * γ₁ + A₁ * d₀) * V₁)) * lam) + 3 * t_act ^ 2)
  set C_br := (lam / (n : ℝ)) *
    (((1 - α) * (3 * p - γ₀) + α * (3 * q + γ₁)) -
      (3 / 2 : ℝ) * (1 - 2 * v) - 3 * (1 - 2 * v) * lam / (8 * (n : ℝ) * v))
  have hb_min := concave_quadratic_ge_min_endpoints (a := 0) (b := -S_act)
    (c := g + f₀ * u + v₀ * lam + χ_act * C_br) le_rfl ⟨hb.2.1, hb.2.2⟩
  obtain ⟨b_e, hb_e_mem, hb_e_le⟩ :
      ∃ b_e ∈ ({b_lo, b_hi} : Set ℝ),
        g + f₀ * u + v₀ * lam + χ_act * C_br - b_e * S_act ≤
          g + f₀ * u + v₀ * lam + χ_act * C_br - b_act * S_act := by
    rcases min_cases (0 * b_lo ^ 2 + -S_act * b_lo + (g + f₀ * u + v₀ * lam + χ_act * C_br))
      (0 * b_hi ^ 2 + -S_act * b_hi + (g + f₀ * u + v₀ * lam + χ_act * C_br)) with hmin | hmin
    · refine ⟨b_lo, by simp, ?_⟩
      rw [hmin.1] at hb_min; linarith
    · refine ⟨b_hi, by simp, ?_⟩
      rw [hmin.1] at hb_min; linarith
  have hχ_min := concave_quadratic_ge_min_endpoints (a := 0) (b := C_br)
    (c := g + f₀ * u + v₀ * lam - b_e * S_act) le_rfl ⟨hχ.2.1, hχ.2.2⟩
  obtain ⟨χ_e, hχ_e_mem, hχ_e_le⟩ :
      ∃ χ_e ∈ ({χ_lo, χ_hi} : Set ℝ),
        g + f₀ * u + v₀ * lam + χ_e * C_br - b_e * S_act ≤
          g + f₀ * u + v₀ * lam + χ_act * C_br - b_e * S_act := by
    rcases min_cases (0 * χ_lo ^ 2 + C_br * χ_lo + (g + f₀ * u + v₀ * lam - b_e * S_act))
      (0 * χ_hi ^ 2 + C_br * χ_hi + (g + f₀ * u + v₀ * lam - b_e * S_act)) with hmin | hmin
    · refine ⟨χ_lo, by simp, ?_⟩
      rw [hmin.1] at hχ_min; linarith
    · refine ⟨χ_hi, by simp, ?_⟩
      rw [hmin.1] at hχ_min; linarith
  have hb_e_pos : 0 < b_e := by
    rcases hb_e_mem with rfl | rfl
    · exact hb.1
    · exact hb.1.trans_le (hb.2.1.trans hb.2.2)
  have hχ_e_pos : 0 < χ_e := by
    rcases hχ_e_mem with rfl | rfl
    · exact hχ.1
    · exact hχ.1.trans_le (hχ.2.1.trans hχ.2.2)
  let φ_α : ℝ → ℝ := fun x =>
    let t_x := ((1 - x) * V₀ + x * V₁) * lam
    g + f₀ * u + v₀ * lam +
      (χ_e * lam / (n : ℝ)) *
        (((1 - x) * (3 * p - γ₀) + x * (3 * q + γ₁)) -
          (3 / 2 : ℝ) * (1 - 2 * v) - 3 * (1 - 2 * v) * lam / (8 * (n : ℝ) * v)) -
      b_e * quarticShiftedMoments p₀ p₁ p₂ p₃ p₄ u t_x
        (((1 - x) * (γ₀ * V₀) + x * (γ₁ * V₁)) * lam)
        ((((1 - x) * (((d₀ - A₀) * γ₀ + A₀ * d₀) * V₀) +
          x * (((A₁ - d₀) * γ₁ + A₁ * d₀) * V₁)) * lam) + 3 * t_x ^ 2)
  have hφ_α_quad : ∃ c₁ c₀ : ℝ, ∀ x : ℝ,
      φ_α x = (-3 * b_e * p₄ * ((V₁ - V₀) * lam) ^ 2) * x ^ 2 + c₁ * x + c₀ := by
    refine ⟨(χ_e * lam / (n : ℝ)) * ((3 * q + γ₁) - (3 * p - γ₀)) -
      b_e * ((p₂ + 3 * p₃ * (-u) + 6 * p₄ * (-u) ^ 2) * ((V₁ - V₀) * lam) +
        (p₃ + 4 * p₄ * (-u)) * ((γ₁ * V₁ - γ₀ * V₀) * lam) +
        p₄ * ((((A₁ - d₀) * γ₁ + A₁ * d₀) * V₁ -
          ((d₀ - A₀) * γ₀ + A₀ * d₀) * V₀) * lam +
          6 * V₀ * (V₁ - V₀) * lam ^ 2)),
      φ_α 0, fun x => ?_⟩
    dsimp [φ_α, quarticShiftedMoments]
    ring
  obtain ⟨c₁_α, c₀_α, hφ_α_eq⟩ := hφ_α_quad
  have hα_conc_coeff : -3 * b_e * p₄ * ((V₁ - V₀) * lam) ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) hp₄) (sq_nonneg _)
  have hα_min : min (φ_α 0) (φ_α 1) ≤ φ_α α := by
    rw [hφ_α_eq 0, hφ_α_eq 1, hφ_α_eq α]
    exact concave_quadratic_ge_min_endpoints (b := c₁_α) (c := c₀_α) hα_conc_coeff hα_mem
  have h_one_class :
      ∀ (V γ J_lin J_const G : ℝ),
        0 ≤ V →
        (∀ lam_e ∈ ({L, U} : Set ℝ),
          0 < endpointGateValue n g f₀ v₀ p₀ p₁ p₂ p₃ p₄ p u
            V γ (J_lin * γ + J_const) G lam_e b_e χ_e) →
        0 < g + f₀ * u + v₀ * lam +
          (χ_e * lam / (n : ℝ)) *
            (G - (3 / 2 : ℝ) * (1 - 2 * v) - 3 * (1 - 2 * v) * lam / (8 * (n : ℝ) * v)) -
          b_e * quarticShiftedMoments p₀ p₁ p₂ p₃ p₄ u (V * lam)
            (γ * V * lam) ((J_lin * γ + J_const) * V * lam + 3 * (V * lam) ^ 2) := by
    intro V γ J_lin J_const G _hV hpos_lam
    let ψ_lam : ℝ → ℝ := fun l =>
      endpointGateValue n g f₀ v₀ p₀ p₁ p₂ p₃ p₄ p u V γ (J_lin * γ + J_const) G l b_e χ_e
    have hv_pos : 0 < v := mul_one_sub_pos_of_mem_Ioo hp_mem
    have h12v_pos : 0 < 1 - 2 * v := by
      dsimp [v, q]
      linarith [one_sub_two_mul_self_sub_pos p]
    have hψ_quad : ∃ c₁ c₀ : ℝ, ∀ l : ℝ,
        ψ_lam l = (-(3 * χ_e * (1 - 2 * v) / (8 * (n : ℝ) ^ 2 * v)) -
          3 * b_e * p₄ * V ^ 2) * l ^ 2 + c₁ * l + c₀ := by
      refine ⟨v₀ + (χ_e / (n : ℝ)) * (G - (3 / 2 : ℝ) * (1 - 2 * v)) -
        b_e * ((p₂ + 3 * p₃ * (-u) + 6 * p₄ * (-u) ^ 2) * V +
          (p₃ + 4 * p₄ * (-u)) * (γ * V) + p₄ * ((J_lin * γ + J_const) * V)),
        ψ_lam 0, fun l => ?_⟩
      dsimp [ψ_lam, endpointGateValue, quarticShiftedMoments, v, q]
      field_simp [hnR_pos.ne', hv_pos.ne']
      ring
    obtain ⟨c₁_l, c₀_l, hψ_eq⟩ := hψ_quad
    have hl_coeff : -(3 * χ_e * (1 - 2 * v) / (8 * (n : ℝ) ^ 2 * v)) - 3 * b_e * p₄ * V ^ 2 ≤ 0 := by
      have ht1 : 0 ≤ 3 * χ_e * (1 - 2 * v) / (8 * (n : ℝ) ^ 2 * v) := by positivity
      have ht2 : 0 ≤ 3 * b_e * p₄ * V ^ 2 := by positivity
      linarith
    have hl_min : min (ψ_lam L) (ψ_lam U) ≤ ψ_lam lam := by
      rw [hψ_eq L, hψ_eq U, hψ_eq lam]
      exact concave_quadratic_ge_min_endpoints (b := c₁_l) (c := c₀_l) hl_coeff ⟨hlam.2.1, hlam.2.2⟩
    have hmin_pos : 0 < min (ψ_lam L) (ψ_lam U) :=
      lt_min (hpos_lam L (by simp)) (hpos_lam U (by simp))
    have hψ_pos : 0 < ψ_lam lam := hmin_pos.trans_le hl_min
    have hψ_val_eq :
        ψ_lam lam =
          g + f₀ * u + v₀ * lam +
            (χ_e * lam / (n : ℝ)) *
              (G - (3 / 2 : ℝ) * (1 - 2 * v) - 3 * (1 - 2 * v) * lam / (8 * (n : ℝ) * v)) -
            b_e * quarticShiftedMoments p₀ p₁ p₂ p₃ p₄ u (V * lam)
              (γ * V * lam) ((J_lin * γ + J_const) * V * lam + 3 * (V * lam) ^ 2) := by
      dsimp [ψ_lam, endpointGateValue, v, q]
      unfold quarticShiftedMoments
      ring
    rwa [← hψ_val_eq]
  have hφ0_pos : 0 < φ_α 0 := by
    let ξ₀ : ℝ → ℝ := fun γ =>
      g + f₀ * u + v₀ * lam +
        (χ_e * lam / (n : ℝ)) *
          ((3 * p - γ) - (3 / 2 : ℝ) * (1 - 2 * v) - 3 * (1 - 2 * v) * lam / (8 * (n : ℝ) * v)) -
        b_e * quarticShiftedMoments p₀ p₁ p₂ p₃ p₄ u (V₀ * lam)
          (γ * V₀ * lam) (((d₀ - A₀) * γ + A₀ * d₀) * V₀ * lam + 3 * (V₀ * lam) ^ 2)
    have hξ₀_aff : ∃ c₁ c₀ : ℝ, ∀ γ : ℝ, ξ₀ γ = 0 * γ ^ 2 + c₁ * γ + c₀ := by
      refine ⟨-(χ_e * lam / (n : ℝ)) -
        b_e * ((p₃ + 4 * p₄ * (-u)) * (V₀ * lam) + p₄ * ((d₀ - A₀) * V₀ * lam)),
        ξ₀ 0, fun γ => ?_⟩
      dsimp [ξ₀, quarticShiftedMoments]
      ring
    obtain ⟨c₁_γ, c₀_γ, hξ₀_eq⟩ := hξ₀_aff
    have hγ_min : min (ξ₀ (-A₀)) (ξ₀ d₀) ≤ ξ₀ γ₀ := by
      rw [hξ₀_eq (-A₀), hξ₀_eq d₀, hξ₀_eq γ₀]
      exact concave_quadratic_ge_min_endpoints (b := c₁_γ) (c := c₀_γ) le_rfl hγ₀_mem
    have hleft_pos : 0 < ξ₀ (-A₀) := by
      apply h_one_class V₀ (-A₀) (d₀ - A₀) (A₀ * d₀) (3 * p - (-A₀)) hV₀_nn
      intro lam_e hlam_e
      have hg := (hgate32 lam_e hlam_e b_e hb_e_mem χ_e hχ_e_mem).1
      have hJ : (d₀ - A₀) * (-A₀) + A₀ * d₀ = (-A₀) ^ 2 := by ring
      rwa [hJ]
    have hright_pos : 0 < ξ₀ d₀ := by
      apply h_one_class V₀ d₀ (d₀ - A₀) (A₀ * d₀) (3 * p - d₀) hV₀_nn
      intro lam_e hlam_e
      have hg := (hgate32 lam_e hlam_e b_e hb_e_mem χ_e hχ_e_mem).2.1
      have hJ : (d₀ - A₀) * d₀ + A₀ * d₀ = d₀ ^ 2 := by ring
      rwa [hJ]
    have hξ_pos : 0 < ξ₀ γ₀ := (lt_min hleft_pos hright_pos).trans_le hγ_min
    have hφ0_eq : φ_α 0 = ξ₀ γ₀ := by
      dsimp [φ_α, ξ₀]
      ring_nf
    rwa [hφ0_eq]
  have hφ1_pos : 0 < φ_α 1 := by
    let ξ₁ : ℝ → ℝ := fun γ =>
      g + f₀ * u + v₀ * lam +
        (χ_e * lam / (n : ℝ)) *
          ((3 * q + γ) - (3 / 2 : ℝ) * (1 - 2 * v) - 3 * (1 - 2 * v) * lam / (8 * (n : ℝ) * v)) -
        b_e * quarticShiftedMoments p₀ p₁ p₂ p₃ p₄ u (V₁ * lam)
          (γ * V₁ * lam) (((A₁ - d₀) * γ + A₁ * d₀) * V₁ * lam + 3 * (V₁ * lam) ^ 2)
    have hξ₁_aff : ∃ c₁ c₀ : ℝ, ∀ γ : ℝ, ξ₁ γ = 0 * γ ^ 2 + c₁ * γ + c₀ := by
      refine ⟨(χ_e * lam / (n : ℝ)) -
        b_e * ((p₃ + 4 * p₄ * (-u)) * (V₁ * lam) + p₄ * ((A₁ - d₀) * V₁ * lam)),
        ξ₁ 0, fun γ => ?_⟩
      dsimp [ξ₁, quarticShiftedMoments]
      ring
    obtain ⟨c₁_γ, c₀_γ, hξ₁_eq⟩ := hξ₁_aff
    have hγ_min : min (ξ₁ (-d₀)) (ξ₁ A₁) ≤ ξ₁ γ₁ := by
      rw [hξ₁_eq (-d₀), hξ₁_eq A₁, hξ₁_eq γ₁]
      exact concave_quadratic_ge_min_endpoints (b := c₁_γ) (c := c₀_γ) le_rfl hγ₁_mem
    have hleft_pos : 0 < ξ₁ (-d₀) := by
      apply h_one_class V₁ (-d₀) (A₁ - d₀) (A₁ * d₀) (3 * q + (-d₀)) hV₁_nn
      intro lam_e hlam_e
      have hg := (hgate32 lam_e hlam_e b_e hb_e_mem χ_e hχ_e_mem).2.2.2
      have hJ : (A₁ - d₀) * (-d₀) + A₁ * d₀ = (-d₀) ^ 2 := by ring
      rwa [hJ]
    have hright_pos : 0 < ξ₁ A₁ := by
      apply h_one_class V₁ A₁ (A₁ - d₀) (A₁ * d₀) (3 * q + A₁) hV₁_nn
      intro lam_e hlam_e
      have hg := (hgate32 lam_e hlam_e b_e hb_e_mem χ_e hχ_e_mem).2.2.1
      have hJ : (A₁ - d₀) * A₁ + A₁ * d₀ = A₁ ^ 2 := by ring
      rwa [hJ]
    have hξ_pos : 0 < ξ₁ γ₁ := (lt_min hleft_pos hright_pos).trans_le hγ_min
    have hφ1_eq : φ_α 1 = ξ₁ γ₁ := by
      dsimp [φ_α, ξ₁]
      ring_nf
    rwa [hφ1_eq]
  have hφ_α_pos : 0 < φ_α α := (lt_min hφ0_pos hφ1_pos).trans_le hα_min
  have hφ_α_eq_act : φ_α α = g + f₀ * u + v₀ * lam + χ_e * C_br - b_e * S_act := by
    dsimp [φ_α, C_br, S_act, t_act]
    ring
  have hgoal_eq :
      g + f₀ * u + v₀ * lam + χ_act * C_br - b_act * S_act =
        g + f₀ * u + v₀ * lam +
          (χ_act * lam / (n : ℝ)) *
            (((1 - α) * (3 * p - γ₀) + α * (3 * q + γ₁)) -
              (3 / 2 : ℝ) * (1 - 2 * v) - 3 * (1 - 2 * v) * lam / (8 * (n : ℝ) * v)) -
          b_act * quarticShiftedMoments p₀ p₁ p₂ p₃ p₄ u t_act
            (((1 - α) * (γ₀ * V₀) + α * (γ₁ * V₁)) * lam)
            ((((1 - α) * (((d₀ - A₀) * γ₀ + A₀ * d₀) * V₀) +
              α * (((A₁ - d₀) * γ₁ + A₁ * d₀) * V₁)) * lam) + 3 * t_act ^ 2) := by
    dsimp [C_br, S_act]
    ring
  linarith [hφ_α_pos, hφ_α_eq_act, hχ_e_le, hb_e_le, hgoal_eq]

/-- **Theorem `dc:finite-test32` / `j:local:direct-finite32` (`Finite-cell comparison from
four endpoint moments`, `main.tex` lines 1264–1324):**
positivity of the 32 endpoint gate evaluations (`4` moment corners × `2` noise endpoints
`{L, U}` × `2` mass endpoints `{b_lo, b_hi}` × `2` cubic multipliers `{χ_lo, χ_hi}`) implies
`positiveCdfScore P n (signPhaseThreshold P n k u) < T` for every actual `StandardizedLaw P`
satisfying the closed-cell support and scalar enclosures (including zero noise and degenerate
support intervals). -/
theorem finite_cell_comparison_32_tests
    (P : ProbabilityMeasure ℝ) (hP : StandardizedLaw P)
    {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    {a₀ a₁ d₀ A₀ A₁ c R₀ p₀ p₁ p₂ p₃ p₄ g f₀ v₀ b_lo b_hi χ_lo χ_hi L U u T : ℝ}
    (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (hinward : a₀ + a₁ ≤ d₀)
    (hd₀_A₀ : d₀ ≤ A₀) (hd₀_A₁ : d₀ ≤ A₁)
    (hB₀ : ∀ᵐ x ∂Mixture.negativeSignNoise P, -A₀ ≤ x ∧ x ≤ a₀)
    (hB₁ : ∀ᵐ x ∂Mixture.positiveSignNoise P, -a₁ ≤ x ∧ x ≤ A₁)
    (hc : 0 < c) (hgap : c ≤ 1 - d₀) (hR₀ : 0 ≤ R₀)
    (hratio : ∀ j, k < j → j ≤ n →
      Mixture.signCountMass P n j ≤ R₀ * Mixture.signCountMass P n k)
    (hp₄ : 0 ≤ p₄)
    (hdom : ∀ z : ℝ,
      -(if 0 < z then (1 : ℝ) else 0) + incomingFloorReward c R₀ z ≤
        quarticPolyEval p₀ p₁ p₂ p₃ p₄ z)
    (hbin : g ≤ rhoB (P (Set.Ioi 0) : ℝ) * (T - Mixture.binomialReferenceScore P n k))
    (hnorm_inc : f₀ * u + v₀ * ((n : ℝ) * Mixture.signNoiseBudget P) ≤
      Real.sqrt (n : ℝ) *
        (gaussianCDF (Mixture.signPhaseThreshold P n k u) -
          gaussianCDF (Mixture.binaryPhaseThreshold P n k)))
    (hb : 0 < b_lo ∧ b_lo ≤ Real.sqrt (n : ℝ) * Mixture.signCountMass P n k ∧
      Real.sqrt (n : ℝ) * Mixture.signCountMass P n k ≤ b_hi)
    (hχ : 0 < χ_lo ∧
      χ_lo ≤ T / (Mixture.signTotalVariance P * Real.sqrt (Mixture.signTotalVariance P)) ∧
      T / (Mixture.signTotalVariance P * Real.sqrt (Mixture.signTotalVariance P)) ≤ χ_hi)
    (hlam : 0 ≤ L ∧ L ≤ (n : ℝ) * Mixture.signNoiseBudget P ∧
      (n : ℝ) * Mixture.signNoiseBudget P ≤ U)
    (hgate32 : ∀ lam_e ∈ ({L, U} : Set ℝ), ∀ b_e ∈ ({b_lo, b_hi} : Set ℝ),
      ∀ χ_e ∈ ({χ_lo, χ_hi} : Set ℝ),
        let p := (P (Set.Ioi 0) : ℝ)
        let V₀ := ((n - k : ℕ) : ℝ) / ((n : ℝ) * (1 - p))
        let V₁ := (k : ℝ) / ((n : ℝ) * p)
        0 < endpointGateValue n g f₀ v₀ p₀ p₁ p₂ p₃ p₄ p u
            V₀ (-A₀) ((-A₀) ^ 2) (3 * p - (-A₀)) lam_e b_e χ_e ∧
          0 < endpointGateValue n g f₀ v₀ p₀ p₁ p₂ p₃ p₄ p u
            V₀ d₀ (d₀ ^ 2) (3 * p - d₀) lam_e b_e χ_e ∧
          0 < endpointGateValue n g f₀ v₀ p₀ p₁ p₂ p₃ p₄ p u
            V₁ A₁ (A₁ ^ 2) (3 * (1 - p) + A₁) lam_e b_e χ_e ∧
          0 < endpointGateValue n g f₀ v₀ p₀ p₁ p₂ p₃ p₄ p u
            V₁ (-d₀) ((-d₀) ^ 2) (3 * (1 - p) + (-d₀)) lam_e b_e χ_e) :
    Mixture.positiveCdfScore P n (Mixture.signPhaseThreshold P n k u) < T := by
  have hw_part : (P (Set.Ioi 0)ᶜ : ℝ) + (P (Set.Ioi 0) : ℝ) = 1 := by
    exact_mod_cast Mixture.partition_masses_add P (Set.Ioi 0) measurableSet_Ioi
  set p : ℝ := (P (Set.Ioi 0) : ℝ)
  set q : ℝ := 1 - p
  have hqc : (P (Set.Ioi 0)ᶜ : ℝ) = q := by dsimp [q]; linarith
  have hp_mem : p ∈ Ioo (0 : ℝ) 1 := by
    dsimp [p]
    rw [probMeasure_coe_eq_measureReal]
    exact hP.real_positive_weight_mem_Ioo
  have hp_pos : 0 < p := hp_mem.1
  have hq_pos : 0 < q := sub_pos.mpr hp_mem.2
  have hnR_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hd₀_nn : 0 ≤ d₀ := (add_nonneg ha₀ ha₁).trans hinward
  have hA₀_nn : 0 ≤ A₀ := hd₀_nn.trans hd₀_A₀
  have hA₁_nn : 0 ≤ A₁ := hd₀_nn.trans hd₀_A₁
  have hB₀_enl : ∀ᵐ x ∂Mixture.negativeSignNoise P, -A₀ ≤ x ∧ x ≤ d₀ := by
    filter_upwards [hB₀] with x hx
    exact ⟨hx.1, hx.2.trans (by linarith)⟩
  have hB₁_enl : ∀ᵐ x ∂Mixture.positiveSignNoise P, -d₀ ≤ x ∧ x ≤ A₁ := by
    filter_upwards [hB₁] with x hx
    exact ⟨by linarith [hx.1], hx.2⟩
  have hπ_pos : 0 < Mixture.signCountMass P n k := by
    unfold Mixture.signCountMass
    exact Mixture.sign_binomialWeight_pos hP n k hk
  have hQ_le_relax := quartic_coupled_discrepancy_le P hP hn hk (u := u) ha₀ ha₁ hinward
    hd₀_A₀ hd₀_A₁ hB₀ hB₁ hc hgap hR₀ hratio hp₄ hdom
  dsimp only at hQ_le_relax
  set s₀ : ℝ := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
  set s₁ : ℝ := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
  set μ₀ : ℝ := ∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P
  set μ₁ : ℝ := ∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P
  set t_act : ℝ := (n - k : ℕ) * s₀ + (k : ℝ) * s₁
  obtain ⟨γ₀, hγ₀_mem, hμ₀_eq⟩ := exists_gamma_on_support hA₀_nn hd₀_nn hB₀_enl
  obtain ⟨γ₁, hγ₁_mem, hμ₁_eq⟩ := exists_gamma_on_support hd₀_nn hA₁_nn hB₁_enl
  change μ₀ = γ₀ * s₀ at hμ₀_eq
  change μ₁ = γ₁ * s₁ at hμ₁_eq
  set s : ℝ := Mixture.signNoiseBudget P
  set lam : ℝ := (n : ℝ) * s
  have hs_eq_sum : s = q * s₀ + p * s₁ := by
    dsimp [s]
    unfold Mixture.signNoiseBudget
    rw [hqc]
  have hs₀_nn : 0 ≤ s₀ := integral_nonneg fun x => sq_nonneg x
  have hs₁_nn : 0 ≤ s₁ := integral_nonneg fun x => sq_nonneg x
  have hs_nn : 0 ≤ s := Mixture.signNoiseBudget_nonneg P
  have hex_α : ∃ α ∈ Icc (0 : ℝ) 1,
      s₀ = lam * (1 - α) / ((n : ℝ) * q) ∧ s₁ = lam * α / ((n : ℝ) * p) := by
    rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
    · have hq0 : 0 ≤ q * s₀ := mul_nonneg hq_pos.le hs₀_nn
      have hp1 : 0 ≤ p * s₁ := mul_nonneg hp_pos.le hs₁_nn
      have hqs₀ : q * s₀ = 0 := by linarith only [hs_eq_sum, hs0, hq0, hp1]
      have hps₁ : p * s₁ = 0 := by linarith only [hs_eq_sum, hs0, hq0, hp1]
      have hs₀_zero : s₀ = 0 := (mul_eq_zero.mp hqs₀).resolve_left hq_pos.ne'
      have hs₁_zero : s₁ = 0 := (mul_eq_zero.mp hps₁).resolve_left hp_pos.ne'
      have hlam_zero : lam = 0 := by dsimp [lam]; rw [← hs0, mul_zero]
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
      · simp [hs₀_zero, hlam_zero]
      · simp [hs₁_zero, hlam_zero]
    · set α : ℝ := p * s₁ / s
      have hα_nn : 0 ≤ α := div_nonneg (mul_nonneg hp_pos.le hs₁_nn) hs_pos.le
      have h1α : 1 - α = q * s₀ / s := by
        dsimp [α]
        field_simp [hs_pos.ne']
        linarith [hs_eq_sum]
      have hα_le : α ≤ 1 := by
        have h1α_nn : 0 ≤ 1 - α := by rw [h1α]; positivity
        linarith
      refine ⟨α, ⟨hα_nn, hα_le⟩, ?_, ?_⟩
      · rw [h1α]
        dsimp [lam]
        field_simp [hnR_pos.ne', hq_pos.ne', hs_pos.ne']
      · dsimp [α, lam]
        field_simp [hnR_pos.ne', hp_pos.ne', hs_pos.ne']
  obtain ⟨α, hα_mem, hs₀_eq, hs₁_eq⟩ := hex_α
  set w : ℝ := Mixture.signTotalVariance P
  have hw_pos : 0 < w := Mixture.signTotalVariance_pos hP
  have hw32_pos : 0 < w * Real.sqrt w := mul_pos hw_pos (Real.sqrt_pos.mpr hw_pos)
  have hT_pos : 0 < T := by
    have h1 : 0 < T / (w * Real.sqrt w) := hχ.1.trans_le hχ.2.1
    exact (div_pos_iff_of_pos_right hw32_pos).mp h1
  have hcube := target_mul_rho_sub_rhoB_ge hP hn hT_pos.le
  dsimp only at hcube
  set b_act : ℝ := Real.sqrt (n : ℝ) * Mixture.signCountMass P n k
  set χ_act : ℝ := T / (w * Real.sqrt w)
  set v : ℝ := p * q
  set V₀ : ℝ := ((n - k : ℕ) : ℝ) / ((n : ℝ) * q)
  set V₁ : ℝ := (k : ℝ) / ((n : ℝ) * p)
  have ht_eq : t_act = ((1 - α) * V₀ + α * V₁) * lam := by
    dsimp [t_act, V₀, V₁]
    rw [hs₀_eq, hs₁_eq]
    field_simp [hnR_pos.ne', hp_pos.ne', hq_pos.ne']
  have hM₃_eq : (n - k : ℕ) * μ₀ + (k : ℝ) * μ₁ =
      ((1 - α) * (γ₀ * V₀) + α * (γ₁ * V₁)) * lam := by
    dsimp [V₀, V₁]
    rw [hμ₀_eq, hμ₁_eq, hs₀_eq, hs₁_eq]
    field_simp [hnR_pos.ne', hp_pos.ne', hq_pos.ne']
  have hM₄_eq :
      (n - k : ℕ) * ((d₀ - A₀) * μ₀ + A₀ * d₀ * s₀) +
          (k : ℝ) * ((A₁ - d₀) * μ₁ + A₁ * d₀ * s₁) + 3 * t_act ^ 2 =
        ((1 - α) * (((d₀ - A₀) * γ₀ + A₀ * d₀) * V₀) +
          α * (((A₁ - d₀) * γ₁ + A₁ * d₀) * V₁)) * lam + 3 * t_act ^ 2 := by
    dsimp [V₀, V₁]
    rw [hμ₀_eq, hμ₁_eq, hs₀_eq, hs₁_eq]
    field_simp [hnR_pos.ne', hp_pos.ne', hq_pos.ne']
  have hGnum_eq :
      3 * v * (s₀ + s₁) - q * μ₀ + p * μ₁ =
        (lam / (n : ℝ)) * ((1 - α) * (3 * p - γ₀) + α * (3 * q + γ₁)) := by
    dsimp [v]
    rw [hμ₀_eq, hμ₁_eq, hs₀_eq, hs₁_eq]
    field_simp [hnR_pos.ne', hp_pos.ne', hq_pos.ne']
    ring
  have hmargin_ge :
      g + f₀ * u + v₀ * lam +
        (χ_act * lam / (n : ℝ)) *
          (((1 - α) * (3 * p - γ₀) + α * (3 * q + γ₁)) -
            (3 / 2 : ℝ) * (1 - 2 * v) - 3 * (1 - 2 * v) * lam / (8 * (n : ℝ) * v)) -
        b_act * quarticShiftedMoments p₀ p₁ p₂ p₃ p₄ u t_act
          (((1 - α) * (γ₀ * V₀) + α * (γ₁ * V₁)) * lam)
          ((((1 - α) * (((d₀ - A₀) * γ₀ + A₀ * d₀) * V₀) +
            α * (((A₁ - d₀) * γ₁ + A₁ * d₀) * V₁)) * lam) + 3 * t_act ^ 2) ≤
      thirdAbsoluteMoment P *
        (T - Mixture.positiveCdfScore P n (Mixture.signPhaseThreshold P n k u)) := by
    rw [Mixture.fixed_target_score_identity P hP n k u T]
    have hQ_scaled :
        Real.sqrt (n : ℝ) *
            (closedCDF (normalizedSumLaw P n) (Mixture.signPhaseThreshold P n k u) -
              Mixture.signCountCDF P n k) ≤
          b_act * quarticShiftedMoments p₀ p₁ p₂ p₃ p₄ u t_act
            (((1 - α) * (γ₀ * V₀) + α * (γ₁ * V₁)) * lam)
            ((((1 - α) * (((d₀ - A₀) * γ₀ + A₀ * d₀) * V₀) +
              α * (((A₁ - d₀) * γ₁ + A₁ * d₀) * V₁)) * lam) + 3 * t_act ^ 2) := by
      have hm := mul_le_mul_of_nonneg_left hQ_le_relax
        (mul_nonneg (Real.sqrt_nonneg (n : ℝ)) hπ_pos.le)
      have hlhs :
          Real.sqrt (n : ℝ) * Mixture.signCountMass P n k *
              ((closedCDF (normalizedSumLaw P n) (Mixture.signPhaseThreshold P n k u) -
                Mixture.signCountCDF P n k) / Mixture.signCountMass P n k) =
            Real.sqrt (n : ℝ) *
              (closedCDF (normalizedSumLaw P n) (Mixture.signPhaseThreshold P n k u) -
                Mixture.signCountCDF P n k) := by
        field_simp [hπ_pos.ne']
      rw [hlhs, hM₃_eq, hM₄_eq] at hm
      exact hm
    have hcube' :
        (χ_act * lam / (n : ℝ)) *
          (((1 - α) * (3 * p - γ₀) + α * (3 * q + γ₁)) -
            (3 / 2 : ℝ) * (1 - 2 * v) - 3 * (1 - 2 * v) * lam / (8 * (n : ℝ) * v)) ≤
          T * (thirdAbsoluteMoment P - rhoB p) := by
      change χ_act *
          ((3 * v * (s₀ + s₁) - q * μ₀ + p * μ₁) -
            s * ((3 / 2 : ℝ) * (1 - 2 * v) + 3 * (1 - 2 * v) * lam / (8 * (n : ℝ) * v))) ≤
        T * (thirdAbsoluteMoment P - rhoB p) at hcube
      refine le_trans ?_ hcube
      apply le_of_eq
      rw [hGnum_eq]
      dsimp [lam]
      field_simp [hnR_pos.ne']
      ring
    linarith [hbin, hnorm_inc, hQ_scaled, hcube']
  have hV₀_nn : 0 ≤ V₀ := by dsimp [V₀]; positivity
  have hV₁_nn : 0 ≤ V₁ := by dsimp [V₁]; positivity
  have hconc_pos := endpoint_gate_32_concave_min hn hp_mem hp₄
    hV₀_nn hV₁_nn hb hχ hlam hα_mem hγ₀_mem hγ₁_mem hgate32
  dsimp only at hconc_pos
  rw [← ht_eq] at hconc_pos
  have hmargin_pos :
      0 < thirdAbsoluteMoment P *
        (T - Mixture.positiveCdfScore P n (Mixture.signPhaseThreshold P n k u)) :=
    hconc_pos.trans_le hmargin_ge
  have hsub_pos := (mul_pos_iff_of_pos_left hP.thirdAbsoluteMoment_pos).mp hmargin_pos
  linarith

/-- **16-test variant of Theorem `dc:finite-test32` (`main.tex`, lines 1286–1288):**
when the cubic bracket `G - (3/2)(1 - 2v) - 3(1 - 2v) U / (8 n v)` is nonnegative at all
4 support corners, only `χ = χ_lo` is needed (`16` endpoint tests instead of `32`). -/
theorem finite_cell_comparison_16_tests
    (P : ProbabilityMeasure ℝ) (hP : StandardizedLaw P)
    {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    {a₀ a₁ d₀ A₀ A₁ c R₀ p₀ p₁ p₂ p₃ p₄ g f₀ v₀ b_lo b_hi χ_lo L U u T : ℝ}
    (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (hinward : a₀ + a₁ ≤ d₀)
    (hd₀_A₀ : d₀ ≤ A₀) (hd₀_A₁ : d₀ ≤ A₁)
    (hB₀ : ∀ᵐ x ∂Mixture.negativeSignNoise P, -A₀ ≤ x ∧ x ≤ a₀)
    (hB₁ : ∀ᵐ x ∂Mixture.positiveSignNoise P, -a₁ ≤ x ∧ x ≤ A₁)
    (hc : 0 < c) (hgap : c ≤ 1 - d₀) (hR₀ : 0 ≤ R₀)
    (hratio : ∀ j, k < j → j ≤ n →
      Mixture.signCountMass P n j ≤ R₀ * Mixture.signCountMass P n k)
    (hp₄ : 0 ≤ p₄)
    (hdom : ∀ z : ℝ,
      -(if 0 < z then (1 : ℝ) else 0) + incomingFloorReward c R₀ z ≤
        quarticPolyEval p₀ p₁ p₂ p₃ p₄ z)
    (hbin : g ≤ rhoB (P (Set.Ioi 0) : ℝ) * (T - Mixture.binomialReferenceScore P n k))
    (hnorm_inc : f₀ * u + v₀ * ((n : ℝ) * Mixture.signNoiseBudget P) ≤
      Real.sqrt (n : ℝ) *
        (gaussianCDF (Mixture.signPhaseThreshold P n k u) -
          gaussianCDF (Mixture.binaryPhaseThreshold P n k)))
    (hb : 0 < b_lo ∧ b_lo ≤ Real.sqrt (n : ℝ) * Mixture.signCountMass P n k ∧
      Real.sqrt (n : ℝ) * Mixture.signCountMass P n k ≤ b_hi)
    (hχ_lo : 0 < χ_lo ∧
      χ_lo ≤ T / (Mixture.signTotalVariance P * Real.sqrt (Mixture.signTotalVariance P)))
    (hlam : 0 ≤ L ∧ L ≤ (n : ℝ) * Mixture.signNoiseBudget P ∧
      (n : ℝ) * Mixture.signNoiseBudget P ≤ U)
    (hcubic_nn :
      let p := (P (Set.Ioi 0) : ℝ)
      let v := p * (1 - p)
      0 ≤ (3 * p - d₀) - (3 / 2 : ℝ) * (1 - 2 * v) - 3 * (1 - 2 * v) * U / (8 * (n : ℝ) * v) ∧
        0 ≤ (3 * (1 - p) - d₀) - (3 / 2 : ℝ) * (1 - 2 * v) -
          3 * (1 - 2 * v) * U / (8 * (n : ℝ) * v))
    (hgate16 : ∀ lam_e ∈ ({L, U} : Set ℝ), ∀ b_e ∈ ({b_lo, b_hi} : Set ℝ),
        let p := (P (Set.Ioi 0) : ℝ)
        let V₀ := ((n - k : ℕ) : ℝ) / ((n : ℝ) * (1 - p))
        let V₁ := (k : ℝ) / ((n : ℝ) * p)
        0 < endpointGateValue n g f₀ v₀ p₀ p₁ p₂ p₃ p₄ p u
            V₀ (-A₀) ((-A₀) ^ 2) (3 * p - (-A₀)) lam_e b_e χ_lo ∧
          0 < endpointGateValue n g f₀ v₀ p₀ p₁ p₂ p₃ p₄ p u
            V₀ d₀ (d₀ ^ 2) (3 * p - d₀) lam_e b_e χ_lo ∧
          0 < endpointGateValue n g f₀ v₀ p₀ p₁ p₂ p₃ p₄ p u
            V₁ A₁ (A₁ ^ 2) (3 * (1 - p) + A₁) lam_e b_e χ_lo ∧
          0 < endpointGateValue n g f₀ v₀ p₀ p₁ p₂ p₃ p₄ p u
            V₁ (-d₀) ((-d₀) ^ 2) (3 * (1 - p) + (-d₀)) lam_e b_e χ_lo) :
    Mixture.positiveCdfScore P n (Mixture.signPhaseThreshold P n k u) < T := by
  set χ_act : ℝ := T / (Mixture.signTotalVariance P * Real.sqrt (Mixture.signTotalVariance P))
  apply finite_cell_comparison_32_tests P hP hn hk ha₀ ha₁ hinward hd₀_A₀ hd₀_A₁
    hB₀ hB₁ hc hgap hR₀ hratio hp₄ hdom hbin hnorm_inc hb
    ⟨hχ_lo.1, hχ_lo.2, le_rfl⟩ hlam
  intro lam_e hlam_e b_e hb_e χ_e hχ_e
  have h16 := hgate16 lam_e hlam_e b_e hb_e
  rcases hχ_e with rfl | rfl
  · exact h16
  · dsimp only at hcubic_nn h16 ⊢
    set p : ℝ := (P (Set.Ioi 0) : ℝ)
    set v : ℝ := p * (1 - p)
    have hp_mem : p ∈ Ioo (0 : ℝ) 1 := by
      dsimp [p]
      rw [probMeasure_coe_eq_measureReal]
      exact hP.real_positive_weight_mem_Ioo
    have hv_pos : 0 < v := mul_one_sub_pos_of_mem_Ioo hp_mem
    have h12v_pos : 0 < 1 - 2 * v := by
      dsimp [v]
      linarith [one_sub_two_mul_self_sub_pos p]
    have hnR_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hlam_e_bounds : 0 ≤ lam_e ∧ lam_e ≤ U := by
      rcases hlam_e with rfl | rfl
      · exact ⟨hlam.1, hlam.2.1.trans hlam.2.2⟩
      · exact ⟨hlam.1.trans (hlam.2.1.trans hlam.2.2), le_rfl⟩
    have hd₀_nn : 0 ≤ d₀ := (add_nonneg ha₀ ha₁).trans hinward
    have hA₀_nn : 0 ≤ A₀ := hd₀_nn.trans hd₀_A₀
    have hA₁_nn : 0 ≤ A₁ := hd₀_nn.trans hd₀_A₁
    have hshift : 3 * (1 - 2 * v) * lam_e / (8 * (n : ℝ) * v) ≤
        3 * (1 - 2 * v) * U / (8 * (n : ℝ) * v) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlam_e_bounds.2 (by positivity)) (by positivity)
    have hmono : ∀ (V γ J₄ G : ℝ),
        0 ≤ G - (3 / 2 : ℝ) * (1 - 2 * v) - 3 * (1 - 2 * v) * U / (8 * (n : ℝ) * v) →
        endpointGateValue n g f₀ v₀ p₀ p₁ p₂ p₃ p₄ p u V γ J₄ G lam_e b_e χ_lo ≤
          endpointGateValue n g f₀ v₀ p₀ p₁ p₂ p₃ p₄ p u V γ J₄ G lam_e b_e χ_act := by
      intro V γ J₄ G hG
      unfold endpointGateValue
      have hbr_nn :
          0 ≤ G - (3 / 2 : ℝ) * (1 - 2 * (p * (1 - p))) -
            3 * (1 - 2 * (p * (1 - p))) * lam_e / (8 * (n : ℝ) * (p * (1 - p))) := by
        dsimp [v] at hG hshift
        linarith
      have hmul :
          (χ_lo * lam_e / (n : ℝ)) *
              (G - (3 / 2 : ℝ) * (1 - 2 * (p * (1 - p))) -
                3 * (1 - 2 * (p * (1 - p))) * lam_e / (8 * (n : ℝ) * (p * (1 - p)))) ≤
            (χ_act * lam_e / (n : ℝ)) *
              (G - (3 / 2 : ℝ) * (1 - 2 * (p * (1 - p))) -
                3 * (1 - 2 * (p * (1 - p))) * lam_e / (8 * (n : ℝ) * (p * (1 - p)))) := by
        apply mul_le_mul_of_nonneg_right _ hbr_nn
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hχ_lo.2 hlam_e_bounds.1) hnR_pos.le
      linarith
    exact ⟨h16.1.trans_le (hmono _ _ _ _ (by linarith [hcubic_nn.1])),
      h16.2.1.trans_le (hmono _ _ _ _ hcubic_nn.1),
      h16.2.2.1.trans_le (hmono _ _ _ _ (by linarith [hcubic_nn.2])),
      h16.2.2.2.trans_le (hmono _ _ _ _ (by linarith [hcubic_nn.2]))⟩

end BerryEsseen
