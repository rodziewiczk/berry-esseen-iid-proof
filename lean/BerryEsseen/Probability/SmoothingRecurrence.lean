module

public import BerryEsseen.Analysis.GaussianScaleCalculus
public import BerryEsseen.Analysis.TaylorRemainderBounds
public import BerryEsseen.Assembly.Sharpness
public import BerryEsseen.Probability.RawLeftSupport

/-!
# One-Step Gaussian Smoothing Recurrence and Predecessor Entry Bounds (`j:smoothing:section`)

This module formalizes **Section `j:smoothing:section`** (`main.tex`, lines 705–848,
`sections/smoothing.tex`) together with **Proposition `j:local:weak-extension`**
(`main.tex`, lines 1661–1677, `sections/assembly.tex`):

1. **Gaussian derivative and constant bounds (`Lemma j:smoothing:gaussian`, lines 712–734):**
   `‖φ''‖_∞ = φ(0) < 2 / 5`, `‖φ'''‖_∞ ≤ 2 / π`, `1 / (4 π) < 2 / 25`, and
   `esseenConstant < 41 / 100`.
2. **One-step Gaussian smoothing (`Theorem j:smoothing:recurrence`, lines 735–768):**
   For every `StandardizedLaw P`, integer `n ≥ 2`, and real threshold `H` (including
   atom collisions on closed events):
   - Conditioning on the first summand bounds
     `|rawSumCDF P n H - ∫ y, G_{n-1}(H - y) dP| ≤ kolmogorovDistance P (n - 1)`.
   - Spatial cubic Taylor expansion cancels `E[X] = 0` and matches `E[X^2] = 1`:
     `|∫ y, G_v(H - y) dP - G_v(H) - (1 / 2) G_v''(H)| ≤ φ(0) ρ(P) / (6 v^(3/2)) < ρ(P) / (15 v^(3/2))`.
   - Variance Taylor expansion via the heat equation `∂_w G_w = G_w'' / 2` gives the exact
     integral `G_{v+1}(H) - G_v(H) - (1 / 2) G_v''(H) = (1 / 4) ∫_{0..1} (1 - t) G_{v+t}^(4)(H) dt`,
     bounded in absolute value by `1 / (4 π v^2) < 2 / (25 v^2)`.
   - Passing to `kolmogorovDistance P n` and `optimalConstant n` proves unconditionally:
     `optimalConstant n ≤ √(n / (n - 1)) * optimalConstant (n - 1) + √n / (15 * (n - 1)^(3/2)) + 2 * √n / (25 * (n - 1)^2)`.
3. **Predecessor entry bounds (`Corollary j:smoothing:entry`, lines 769–803, and
   `Lemma j:smoothing:entry25`, lines 806–840):**
   - For `n ≥ 40` and `optimalConstant (n - 1) ≤ esseenConstant ≤ optimalConstant n`:
     `0 ≤ n (C_n - C_E) < 1433 / 4875 < 3 / 10`, `C_n < 167 / 400 < 4226 / 10000`, and
     zero predecessor loss (both for `C_{n-1}` and for every law's own predecessor score),
     immediately discharging the predecessor-loss premise in `RawLeftSupport.lean`.
   - For `n ≥ 25` and `optimalConstant (n - 1) ≤ esseenConstant ≤ optimalConstant n`:
     `n (C_n - C_E) < 4177 / 13824 < 303 / 1000` and `C_n < 145873 / 345600 < 423 / 1000`.
4. **Weak two-predecessor extension (`Proposition j:local:weak-extension`, lines 1661–1677):**
   Combines `exists_rawRatio_eq_optimalConstant` and `smoothing_entry_from_40` with explicit
   local (`43 ≤ n ≤ 46`) and uniform (`n ≥ 47`) exclusion hypotheses to deduce `weakStep`
   and connect directly to `FullManuscriptStatement`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

/-! ## 1. Gaussian derivative and constant bounds (`Lemma j:smoothing:gaussian`) -/

/-- Uniform third-derivative bound `|gaussianDensityD3 x| ≤ 2 / π` (`Lemma j:smoothing:gaussian`). -/
theorem abs_gaussianDensityD3_le_two_div_pi (x : ℝ) :
    |gaussianDensityD3 x| ≤ 2 / Real.pi := by
  have h := abs_deriv3_gaussianPDFReal_le_two_div_pi x
  rwa [deriv3_gaussianPDFReal_eq] at h

/-- Attainment `|gaussianDensityD2 0| = φ(0)` (`‖φ''‖_∞ = φ(0)`). -/
theorem abs_gaussianDensityD2_zero_eq :
    |gaussianDensityD2 0| = gaussianPDFReal 0 1 0 := by
  unfold gaussianDensityD2
  simp [abs_of_nonneg (gaussianPDFReal_nonneg 0 1 0)]

/-- Rational bound `1 / (4 π) < 2 / 25` (`Lemma j:smoothing:gaussian`). -/
theorem one_div_four_pi_lt_two_twenty_fifths :
    1 / (4 * Real.pi) < (2 / 25 : ℝ) := by
  have h4pi : 0 < 4 * Real.pi := by positivity
  rw [div_lt_iff₀ h4pi]
  nlinarith [certConstPi_lower]

/-- Rational bound `esseenConstant < 41 / 100` (`Lemma j:smoothing:gaussian`). -/
theorem esseenConstant_lt_41_div_100 :
    esseenConstant < (41 / 100 : ℝ) := by
  linarith [certConstCE_upper]

/-- Complete bundle of **Lemma `j:smoothing:gaussian`** (`main.tex`, lines 712–719). -/
theorem smoothing_gaussian_bounds :
    (∀ x : ℝ, |gaussianDensityD2 x| ≤ gaussianPDFReal 0 1 0) ∧
      |gaussianDensityD2 0| = gaussianPDFReal 0 1 0 ∧
      gaussianPDFReal 0 1 0 < (2 / 5 : ℝ) ∧
      (∀ x : ℝ, |gaussianDensityD3 x| ≤ 2 / Real.pi) ∧
      1 / (4 * Real.pi) < (2 / 25 : ℝ) ∧
      esseenConstant < (41 / 100 : ℝ) :=
  ⟨abs_gaussianDensityD2_le, abs_gaussianDensityD2_zero_eq, certConstPhi0_upper,
    abs_gaussianDensityD3_le_two_div_pi, one_div_four_pi_lt_two_twenty_fifths,
    esseenConstant_lt_41_div_100⟩

/-! ## 2. Spatial and variance Gaussian Taylor remainders -/

/-- Sharp third-derivative bound `|G_v'''(z)| ≤ φ(0) / (v * √v)` for `0 < v`. -/
theorem abs_gaussianScaledD3_le_phi0 {v : ℝ} (hv : 0 < v) (z : ℝ) :
    |gaussianScaledD3 v z| ≤ gaussianPDFReal 0 1 0 / (v * Real.sqrt v) := by
  rw [gaussianScaledD3, abs_div, abs_of_pos (mul_pos hv (Real.sqrt_pos.mpr hv))]
  exact div_le_div_of_nonneg_right (abs_gaussianDensityD2_le _) (by positivity)

/-- Sharp fourth-derivative bound `|G_w^(4)(z)| ≤ (2 / π) / w^2` for `0 < w`. -/
theorem abs_gaussianScaledD4_le_two_div_pi {w : ℝ} (hw : 0 < w) (z : ℝ) :
    |gaussianScaledD4 w z| ≤ (2 / Real.pi) / w ^ 2 := by
  rw [gaussianScaledD4, abs_div, abs_of_pos (sq_pos_of_pos hw)]
  exact div_le_div_of_nonneg_right (abs_gaussianDensityD3_le_two_div_pi _) (sq_nonneg w)

/-- Pointwise spatial Taylor remainder for `y ↦ G_v(H - y)` expanded around `0`. -/
theorem abs_gaussianScaledCDF_sub_taylor_le {v : ℝ} (hv : 0 < v) (H y : ℝ) :
    |gaussianScaledCDF v (H - y) - gaussianScaledCDF v H + y * gaussianScaledD1 v H -
        y ^ 2 / 2 * gaussianScaledD2 v H| ≤
      gaussianPDFReal 0 1 0 / (6 * (v * Real.sqrt v)) * |y| ^ 3 := by
  have hrem :=
    abs_second_order_remainder_le (f := gaussianScaledCDF v) (f₁ := gaussianScaledD1 v)
      (f₂ := gaussianScaledD2 v) (f₃ := gaussianScaledD3 v) H (H - y)
      (gaussianPDFReal 0 1 0 / (v * Real.sqrt v))
      (fun t _ => hasDerivAt_gaussianScaledCDF_x v t)
      (fun t _ => hasDerivAt_gaussianScaledD1_x hv t)
      (fun t _ => hasDerivAt_gaussianScaledD2_x hv t)
      (fun t _ => abs_gaussianScaledD3_le_phi0 hv t)
  have hlhs :
      gaussianScaledCDF v (H - y) - gaussianScaledCDF v H -
          (H - y - H) * gaussianScaledD1 v H -
          (H - y - H) ^ 2 / 2 * gaussianScaledD2 v H =
        gaussianScaledCDF v (H - y) - gaussianScaledCDF v H + y * gaussianScaledD1 v H -
          y ^ 2 / 2 * gaussianScaledD2 v H := by
    ring
  have habs : |H - y - H| = |y| := by
    rw [show H - y - H = -y by ring, abs_neg]
  have hrhs :
      gaussianPDFReal 0 1 0 / (v * Real.sqrt v) * |y| ^ 3 / 6 =
        gaussianPDFReal 0 1 0 / (6 * (v * Real.sqrt v)) * |y| ^ 3 := by
    ring
  rw [hlhs, habs, hrhs] at hrem
  exact hrem

/-- `y ↦ G_v(H - y)` is integrable under any Borel probability measure `P`. -/
theorem integrable_gaussianScaledCDF_sub (P : ProbabilityMeasure ℝ) (v H : ℝ) :
    Integrable (fun y : ℝ => gaussianScaledCDF v (H - y)) (P : Measure ℝ) := by
  have hcont_cdf : Continuous gaussianCDF :=
    Differentiable.continuous fun z => (hasDerivAt_gaussianCDF z).differentiableAt
  have hcont : Continuous (fun y : ℝ => gaussianScaledCDF v (H - y)) := by
    unfold gaussianScaledCDF
    exact hcont_cdf.comp (by fun_prop)
  refine (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun y => by
    unfold gaussianScaledCDF
    rw [Real.norm_eq_abs, abs_of_pos (gaussianCDF_pos _)]
    exact (gaussianCDF_lt_one _).le

/-- Spatial smoothing expectation bound under a standardized marginal (`main.tex`, eq. 752–754):
`|∫ G_v(H - y) dP - G_v(H) - (1 / 2) G_v''(H)| ≤ φ(0) ρ(P) / (6 v^(3/2))`. -/
theorem abs_integral_gaussianScaledCDF_sub_taylor_le
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {v : ℝ} (hv : 0 < v) (H : ℝ) :
    |(∫ y : ℝ, gaussianScaledCDF v (H - y) ∂(P : Measure ℝ)) -
        gaussianScaledCDF v H - gaussianScaledD2 v H / 2| ≤
      gaussianPDFReal 0 1 0 * thirdAbsoluteMoment P / (6 * (v * Real.sqrt v)) := by
  let R : ℝ → ℝ := fun y =>
    gaussianScaledCDF v (H - y) - gaussianScaledCDF v H + y * gaussianScaledD1 v H -
      y ^ 2 / 2 * gaussianScaledD2 v H
  have hIntG : Integrable (fun y : ℝ => gaussianScaledCDF v (H - y)) (P : Measure ℝ) :=
    integrable_gaussianScaledCDF_sub P v H
  have hInt1 : Integrable (fun y : ℝ => y * gaussianScaledD1 v H) (P : Measure ℝ) :=
    hP.integrable_id.mul_const _
  have hInt2 : Integrable (fun y : ℝ => y ^ 2 / 2 * gaussianScaledD2 v H) (P : Measure ℝ) :=
    (hP.integrable_sq.div_const 2).mul_const _
  have hIntR : Integrable R (P : Measure ℝ) :=
    ((hIntG.sub (integrable_const _)).add hInt1).sub hInt2
  have hint_eq :
      (∫ y : ℝ, R y ∂(P : Measure ℝ)) =
        (∫ y : ℝ, gaussianScaledCDF v (H - y) ∂(P : Measure ℝ)) -
          gaussianScaledCDF v H - gaussianScaledD2 v H / 2 := by
    have h12 : Integrable (fun y : ℝ => gaussianScaledCDF v (H - y) - gaussianScaledCDF v H)
        (P : Measure ℝ) := hIntG.sub (integrable_const _)
    have h123 : Integrable
        (fun y : ℝ => gaussianScaledCDF v (H - y) - gaussianScaledCDF v H +
          y * gaussianScaledD1 v H) (P : Measure ℝ) := h12.add hInt1
    have s1 := integral_sub h123 hInt2
    have s2 := integral_add h12 hInt1
    have s3 := integral_sub hIntG (integrable_const (gaussianScaledCDF v H))
    dsimp [R]
    rw [s1, s2, s3, integral_const, probReal_univ, one_smul,
      integral_mul_const, hP.mean_zero, zero_mul, add_zero,
      integral_mul_const, integral_div, hP.second_moment_one]
    ring
  rw [← hint_eq]
  have hnorm := norm_integral_le_integral_norm R (μ := (P : Measure ℝ))
  rw [Real.norm_eq_abs] at hnorm
  refine hnorm.trans ?_
  have hmono :
      (∫ y : ℝ, ‖R y‖ ∂(P : Measure ℝ)) ≤
        ∫ y : ℝ, (gaussianPDFReal 0 1 0 / (6 * (v * Real.sqrt v))) * |y| ^ 3 ∂(P : Measure ℝ) := by
    apply integral_mono hIntR.norm (hP.integrable_abs_cube.const_mul _)
    intro y
    dsimp only
    rw [Real.norm_eq_abs]
    exact abs_gaussianScaledCDF_sub_taylor_le hv H y
  refine hmono.trans ?_
  rw [integral_const_mul]
  unfold thirdAbsoluteMoment
  ring_nf
  exact le_rfl

/-- Strict rational-constant form `< ρ(P) / (15 v^(3/2))` (`main.tex`, eq. 753). -/
theorem abs_integral_gaussianScaledCDF_sub_taylor_lt
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {v : ℝ} (hv : 0 < v) (H : ℝ) :
    |(∫ y : ℝ, gaussianScaledCDF v (H - y) ∂(P : Measure ℝ)) -
        gaussianScaledCDF v H - gaussianScaledD2 v H / 2| <
      thirdAbsoluteMoment P / (15 * (v * Real.sqrt v)) := by
  refine (abs_integral_gaussianScaledCDF_sub_taylor_le hP hv H).trans_lt ?_
  have hv32 : 0 < v * Real.sqrt v := mul_pos hv (Real.sqrt_pos.mpr hv)
  have hrho : 0 < thirdAbsoluteMoment P := hP.thirdAbsoluteMoment_pos
  have hkappa := certConstKappa_upper
  have h1 :
      gaussianPDFReal 0 1 0 * thirdAbsoluteMoment P / (6 * (v * Real.sqrt v)) =
        (gaussianPDFReal 0 1 0 / 6) * (thirdAbsoluteMoment P / (v * Real.sqrt v)) := by
    ring
  have h2 :
      thirdAbsoluteMoment P / (15 * (v * Real.sqrt v)) =
        (1 / 15 : ℝ) * (thirdAbsoluteMoment P / (v * Real.sqrt v)) := by
    ring
  rw [h1, h2]
  exact mul_lt_mul_of_pos_right hkappa (div_pos hrho hv32)

/-- Exact heat-equation variance remainder (`main.tex`, eq. 759–760):
`G_{v+1}(H) - G_v(H) - (1 / 2) G_v''(H) = (1 / 4) ∫_{0..1} (1 - t) G_{v+t}^(4)(H) dt`. -/
theorem gaussianScaledCDF_add_one_sub_eq_integral {v : ℝ} (hv : 0 < v) (H : ℝ) :
    gaussianScaledCDF (v + 1) H - gaussianScaledCDF v H - gaussianScaledD2 v H / 2 =
      (1 / 4 : ℝ) * ∫ t in (0 : ℝ)..1, (1 - t) * gaussianScaledD4 (v + t) H := by
  let g : ℝ → ℝ := fun t =>
    gaussianScaledCDF (v + t) H + (1 - t) * (gaussianScaledD2 (v + t) H / 2)
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt g ((1 - t) * gaussianScaledD4 (v + t) H / 4) t := by
    intro t ht
    have hvt : 0 < v + t := by linarith [ht.1]
    have hshift : HasDerivAt (fun s : ℝ => v + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add v
    have hd_cdf : HasDerivAt (fun s : ℝ => gaussianScaledCDF (v + s) H)
        (gaussianScaledD2 (v + t) H / 2) t := by
      convert (hasDerivAt_gaussianScaledCDF_variance hvt H).comp t hshift using 1
      · rfl
      · ring
    have hd_d2 : HasDerivAt (fun s : ℝ => gaussianScaledD2 (v + s) H / 2)
        (gaussianScaledD4 (v + t) H / 4) t := by
      convert ((hasDerivAt_gaussianScaledD2_variance hvt H).comp t hshift).div_const 2 using 1
      · rfl
      · ring
    have hd_lin : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    refine (hd_cdf.add (hd_lin.mul hd_d2)).congr_deriv ?_
    ring
  have hcont_d4 : ContinuousOn (fun t : ℝ => (1 - t) * gaussianScaledD4 (v + t) H / 4)
      (Icc 0 1) := by
    refine ContinuousOn.div_const (continuousOn_const.sub continuousOn_id |>.mul ?_) 4
    unfold gaussianScaledD4
    refine ContinuousOn.div ?_ (by fun_prop) (fun t ht => (sq_pos_of_pos (by linarith [ht.1])).ne')
    refine continuous_gaussianDensityD3.comp_continuousOn ?_
    exact continuousOn_const.div (Real.continuous_sqrt.continuousOn.comp (by fun_prop) (mapsTo_univ _ _))
      (fun t ht => (Real.sqrt_pos.mpr (by linarith [ht.1])).ne')
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hg_deriv t (by simpa [uIcc_of_le (zero_le_one' ℝ)] using ht))
    (hcont_d4.intervalIntegrable_of_Icc zero_le_one)
  have hdiv :
      (∫ t in (0 : ℝ)..1, (1 - t) * gaussianScaledD4 (v + t) H / 4) =
        (1 / 4 : ℝ) * ∫ t in (0 : ℝ)..1, (1 - t) * gaussianScaledD4 (v + t) H := by
    rw [intervalIntegral.integral_div, one_div_mul_eq_div]
  rw [← hdiv, hint]
  dsimp [g]
  simp only [add_zero]
  ring

/-- Sharp variance-shift bound `|G_{v+1}(H) - G_v(H) - (1 / 2) G_v''(H)| ≤ 1 / (4 π v^2)`
(`main.tex`, line 763). -/
theorem abs_gaussianScaledCDF_add_one_sub_le {v : ℝ} (hv : 0 < v) (H : ℝ) :
    |gaussianScaledCDF (v + 1) H - gaussianScaledCDF v H - gaussianScaledD2 v H / 2| ≤
      1 / (4 * Real.pi * v ^ 2) := by
  rw [gaussianScaledCDF_add_one_sub_eq_integral hv H, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  have hbound : ∀ t ∈ Ioc (0 : ℝ) 1,
      ‖(1 - t) * gaussianScaledD4 (v + t) H‖ ≤ ((2 / Real.pi) / v ^ 2) * (1 - t) := by
    intro t ht
    have hvt : 0 < v + t := by linarith [ht.1]
    have h1t : 0 ≤ 1 - t := by linarith [ht.2]
    have hv_sq_le : v ^ 2 ≤ (v + t) ^ 2 := by nlinarith [ht.1, hv]
    have hd4 : |gaussianScaledD4 (v + t) H| ≤ (2 / Real.pi) / v ^ 2 :=
      (abs_gaussianScaledD4_le_two_div_pi hvt H).trans
        (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hv) hv_sq_le)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1t, mul_comm]
    exact mul_le_mul_of_nonneg_right hd4 h1t
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le
    (f := fun t => (1 - t) * gaussianScaledD4 (v + t) H)
    (g := fun t => ((2 / Real.pi) / v ^ 2) * (1 - t)) (μ := volume) zero_le_one
    (Filter.Eventually.of_forall hbound)
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  rw [Real.norm_eq_abs] at hint_le
  have hint_eval :
      (∫ t in (0 : ℝ)..1, ((2 / Real.pi) / v ^ 2) * (1 - t)) =
        ((2 / Real.pi) / v ^ 2) * (1 / 2) := by
    rw [intervalIntegral.integral_const_mul]
    have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ => t - t ^ 2 / 2) (1 - x) x := by
      intro x
      refine ((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv ?_
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    norm_num
  rw [hint_eval] at hint_le
  calc
    (1 / 4 : ℝ) * |∫ t in (0 : ℝ)..1, (1 - t) * gaussianScaledD4 (v + t) H| ≤
        (1 / 4 : ℝ) * (((2 / Real.pi) / v ^ 2) * (1 / 2)) :=
      mul_le_mul_of_nonneg_left hint_le (by norm_num)
    _ = 1 / (4 * Real.pi * v ^ 2) := by
      field_simp [Real.pi_pos.ne', hv.ne']

/-- Strict rational variance-shift bound `< 2 / (25 v^2)` (`main.tex`, line 763). -/
theorem abs_gaussianScaledCDF_add_one_sub_lt {v : ℝ} (hv : 0 < v) (H : ℝ) :
    |gaussianScaledCDF (v + 1) H - gaussianScaledCDF v H - gaussianScaledD2 v H / 2| <
      2 / (25 * v ^ 2) := by
  refine (abs_gaussianScaledCDF_add_one_sub_le hv H).trans_lt ?_
  have hv2 : 0 < v ^ 2 := sq_pos_of_pos hv
  have h1 : 1 / (4 * Real.pi * v ^ 2) = (1 / (4 * Real.pi)) * (1 / v ^ 2) := by ring
  have h2 : 2 / (25 * v ^ 2) = (2 / 25 : ℝ) * (1 / v ^ 2) := by ring
  rw [h1, h2]
  exact mul_lt_mul_of_pos_right one_div_four_pi_lt_two_twenty_fifths (by positivity)

/-! ## 3. Conditioning and one-step smoothing (`Theorem j:smoothing:recurrence`) -/

/-- Conditioning inequality on the closed event `{S_n ≤ H}` (`main.tex`, eq. 747),
retaining arbitrary atoms in `P` and `S_{n-1}`:
`|rawSumCDF P n H - ∫ y, G_{n-1}(H - y) dP| ≤ kolmogorovDistance P (n - 1)`. -/
theorem abs_rawSumCDF_sub_integral_gaussianScaledCDF_le
    (P : ProbabilityMeasure ℝ) {n : ℕ} (hn : 2 ≤ n) (H : ℝ) :
    |rawSumCDF P n H -
        ∫ y : ℝ, gaussianScaledCDF ((n - 1 : ℕ) : ℝ) (H - y) ∂(P : Measure ℝ)| ≤
      kolmogorovDistance P (n - 1) := by
  have hn_pos : 0 < n := by omega
  have hm_pos : 0 < n - 1 := by omega
  rw [← integral_rawSumCDF_pred P n hn_pos H,
    ← integral_sub (integrable_rawSumCDF_sub P (n - 1) H)
      (integrable_gaussianScaledCDF_sub P ((n - 1 : ℕ) : ℝ) H)]
  have hnorm := norm_integral_le_integral_norm
    (fun y : ℝ => rawSumCDF P (n - 1) (H - y) - gaussianScaledCDF ((n - 1 : ℕ) : ℝ) (H - y))
    (μ := (P : Measure ℝ))
  rw [Real.norm_eq_abs] at hnorm
  refine hnorm.trans ?_
  have hpt : ∀ y : ℝ,
      ‖rawSumCDF P (n - 1) (H - y) - gaussianScaledCDF ((n - 1 : ℕ) : ℝ) (H - y)‖ ≤
        kolmogorovDistance P (n - 1) := by
    intro y
    rw [Real.norm_eq_abs]
    have hraw := closedCDF_normalizedSumLaw_raw P (n - 1) hm_pos (H - y)
    unfold rawSumCDF gaussianScaledCDF
    rw [← hraw]
    exact cdfError_le_kolmogorovDistance P (n - 1) ((H - y) / Real.sqrt ((n - 1 : ℕ) : ℝ))
  have hmono := integral_mono
    ((integrable_rawSumCDF_sub P (n - 1) H).sub
      (integrable_gaussianScaledCDF_sub P ((n - 1 : ℕ) : ℝ) H)).norm
    (integrable_const (kolmogorovDistance P (n - 1))) hpt
  simpa [integral_const] using hmono

/-- Individual-law Kolmogorov-distance one-step smoothing bound (`n ≥ 2`, sharp constants). -/
theorem StandardizedLaw.kolmogorovDistance_le_pred_smoothing
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {n : ℕ} (hn : 2 ≤ n) :
    let v : ℝ := ((n - 1 : ℕ) : ℝ)
    kolmogorovDistance P n ≤
      kolmogorovDistance P (n - 1) +
        gaussianPDFReal 0 1 0 * thirdAbsoluteMoment P / (6 * (v * Real.sqrt v)) +
        1 / (4 * Real.pi * v ^ 2) := by
  dsimp only
  set v : ℝ := ((n - 1 : ℕ) : ℝ)
  have hm_pos : 0 < n - 1 := by omega
  have hn_pos : 0 < n := by omega
  have hv : 0 < v := Nat.cast_pos.mpr hm_pos
  have hnR_eq : (n : ℝ) = v + 1 := by
    dsimp [v]
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    ring
  apply csSup_le (Set.range_nonempty (cdfError P n))
  rintro _ ⟨x, rfl⟩
  set H : ℝ := x * Real.sqrt (n : ℝ)
  have hx_eq : x = H / Real.sqrt (n : ℝ) := by
    have hns : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)).ne'
    dsimp [H]
    field_simp [hns]
  rw [hx_eq]
  unfold cdfError
  rw [closedCDF_normalizedSumLaw_raw P n hn_pos H]
  change |rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))| ≤ _
  have hGv1 : gaussianCDF (H / Real.sqrt (n : ℝ)) = gaussianScaledCDF (v + 1) H := by
    unfold gaussianScaledCDF
    rw [hnR_eq]
  rw [hGv1]
  have h1 := abs_rawSumCDF_sub_integral_gaussianScaledCDF_le P hn H
  have h2 := abs_integral_gaussianScaledCDF_sub_taylor_le hP hv H
  have h3 := abs_gaussianScaledCDF_add_one_sub_le hv H
  set I := ∫ y : ℝ, gaussianScaledCDF v (H - y) ∂(P : Measure ℝ)
  set A := rawSumCDF P n H - I
  set B := I - gaussianScaledCDF v H - gaussianScaledD2 v H / 2
  set D := -(gaussianScaledCDF (v + 1) H - gaussianScaledCDF v H - gaussianScaledD2 v H / 2)
  have hsum : rawSumCDF P n H - gaussianScaledCDF (v + 1) H = A + B + D := by
    dsimp [A, B, D]
    ring
  rw [hsum]
  have hD : |D| ≤ 1 / (4 * Real.pi * v ^ 2) := by
    dsimp [D]
    rwa [abs_neg]
  linarith [abs_add_le (A + B) D, abs_add_le A B, h1, h2, hD]

/-- Individual-law normalized-score one-step smoothing bound (`n ≥ 2`, sharp constants). -/
theorem StandardizedLaw.normalizedScore_le_pred_smoothing
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {n : ℕ} (hn : 2 ≤ n) :
    let v : ℝ := ((n - 1 : ℕ) : ℝ)
    normalizedScore P n ≤
      Real.sqrt ((n : ℝ) / v) * normalizedScore P (n - 1) +
        gaussianPDFReal 0 1 0 * Real.sqrt (n : ℝ) / (6 * (v * Real.sqrt v)) +
        Real.sqrt (n : ℝ) / (4 * Real.pi * v ^ 2) := by
  dsimp only
  set v : ℝ := ((n - 1 : ℕ) : ℝ)
  have hm_pos : 0 < n - 1 := by omega
  have hv : 0 < v := Nat.cast_pos.mpr hm_pos
  have hv_sqrt : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hrho_pos : 0 < thirdAbsoluteMoment P := hP.thirdAbsoluteMoment_pos
  have hrho_ge_one : 1 ≤ thirdAbsoluteMoment P := hP.thirdAbsoluteMoment_ge_one
  have hk := hP.kolmogorovDistance_le_pred_smoothing hn
  dsimp only at hk
  have hk' :
      kolmogorovDistance P n ≤
        kolmogorovDistance P (n - 1) +
          gaussianPDFReal 0 1 0 * thirdAbsoluteMoment P / (6 * (v * Real.sqrt v)) +
          thirdAbsoluteMoment P / (4 * Real.pi * v ^ 2) := by
    have hvar : 1 / (4 * Real.pi * v ^ 2) ≤ thirdAbsoluteMoment P / (4 * Real.pi * v ^ 2) :=
      div_le_div_of_nonneg_right hrho_ge_one (by positivity)
    linarith
  unfold normalizedScore
  rw [div_le_iff₀ hrho_pos]
  have hmul := mul_le_mul_of_nonneg_left hk' (Real.sqrt_nonneg (n : ℝ))
  refine hmul.trans_eq ?_
  rw [Real.sqrt_div (Nat.cast_nonneg n)]
  field_simp [hv_sqrt.ne', hrho_pos.ne', Real.pi_pos.ne', hv.ne']
  ring

/-- Sharp-constant form of **Theorem `j:smoothing:recurrence`** (`n ≥ 2`), retaining
`φ(0) / 6` and `1 / (4 π)`. -/
theorem optimalConstant_le_smoothing_recurrence_sharp {n : ℕ} (hn : 2 ≤ n) :
    let v : ℝ := ((n - 1 : ℕ) : ℝ)
    optimalConstant n ≤
      Real.sqrt ((n : ℝ) / v) * optimalConstant (n - 1) +
        gaussianPDFReal 0 1 0 * Real.sqrt (n : ℝ) / (6 * (v * Real.sqrt v)) +
        Real.sqrt (n : ℝ) / (4 * Real.pi * v ^ 2) := by
  dsimp only
  set v : ℝ := ((n - 1 : ℕ) : ℝ)
  apply csSup_le (scoreSet_nonempty n)
  rintro _ ⟨P, hP, rfl⟩
  have h1 := hP.normalizedScore_le_pred_smoothing hn
  dsimp only at h1
  have h2 :
      Real.sqrt ((n : ℝ) / v) * normalizedScore P (n - 1) ≤
        Real.sqrt ((n : ℝ) / v) * optimalConstant (n - 1) :=
    mul_le_mul_of_nonneg_left (normalizedScore_le_optimalConstant hP (n - 1)) (Real.sqrt_nonneg _)
  linarith

/-- **Theorem `j:smoothing:recurrence` (`One-step smoothing`, `main.tex` eq. 738–740):**
for every integer `n ≥ 2`,
`C_n ≤ √(n / (n - 1)) * C_{n - 1} + √n / (15 * (n - 1)^(3/2)) + 2 * √n / (25 * (n - 1)^2)`. -/
theorem optimalConstant_le_smoothing_recurrence {n : ℕ} (hn : 2 ≤ n) :
    let v : ℝ := ((n - 1 : ℕ) : ℝ)
    optimalConstant n ≤
      Real.sqrt ((n : ℝ) / v) * optimalConstant (n - 1) +
        Real.sqrt (n : ℝ) / (15 * (v * Real.sqrt v)) +
        2 * Real.sqrt (n : ℝ) / (25 * v ^ 2) := by
  dsimp only
  set v : ℝ := ((n - 1 : ℕ) : ℝ)
  have hm_pos : 0 < n - 1 := by omega
  have hn_pos : 0 < n := by omega
  have hv : 0 < v := Nat.cast_pos.mpr hm_pos
  have hv32 : 0 < v * Real.sqrt v := mul_pos hv (Real.sqrt_pos.mpr hv)
  have hn_sqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
  have hsharp := optimalConstant_le_smoothing_recurrence_sharp hn
  dsimp only at hsharp
  have hterm1 :
      gaussianPDFReal 0 1 0 * Real.sqrt (n : ℝ) / (6 * (v * Real.sqrt v)) <
        Real.sqrt (n : ℝ) / (15 * (v * Real.sqrt v)) := by
    have h1 :
        gaussianPDFReal 0 1 0 * Real.sqrt (n : ℝ) / (6 * (v * Real.sqrt v)) =
          (gaussianPDFReal 0 1 0 / 6) * (Real.sqrt (n : ℝ) / (v * Real.sqrt v)) := by ring
    have h2 :
        Real.sqrt (n : ℝ) / (15 * (v * Real.sqrt v)) =
          (1 / 15 : ℝ) * (Real.sqrt (n : ℝ) / (v * Real.sqrt v)) := by ring
    rw [h1, h2]
    exact mul_lt_mul_of_pos_right certConstKappa_upper (div_pos hn_sqrt hv32)
  have hterm2 :
      Real.sqrt (n : ℝ) / (4 * Real.pi * v ^ 2) <
        2 * Real.sqrt (n : ℝ) / (25 * v ^ 2) := by
    have h1 : Real.sqrt (n : ℝ) / (4 * Real.pi * v ^ 2) =
        (1 / (4 * Real.pi)) * (Real.sqrt (n : ℝ) / v ^ 2) := by ring
    have h2 : 2 * Real.sqrt (n : ℝ) / (25 * v ^ 2) =
        (2 / 25 : ℝ) * (Real.sqrt (n : ℝ) / v ^ 2) := by ring
    rw [h1, h2]
    exact mul_lt_mul_of_pos_right one_div_four_pi_lt_two_twenty_fifths
      (div_pos hn_sqrt (sq_pos_of_pos hv))
  linarith

/-! ## 4. Entry from a sharp predecessor (`Corollary j:smoothing:entry` and `Lemma j:smoothing:entry25`) -/

/-- Algebraic core of the predecessor excess bound (`main.tex`, eqs. 786–788 & 817–819):
if `n ≥ 2` and `C_{n-1} ≤ C_E`, then
`n (C_n - C_E) ≤ (n / (n - 1)) * (C_E / (s + 1) + s / 15 + 2 s / (25 * √(n - 1)))`,
where `s = √(n / (n - 1))`. -/
theorem scaled_excess_le_of_pred_le_esseenConstant
    {n : ℕ} (hn : 2 ≤ n) (hpred : optimalConstant (n - 1) ≤ esseenConstant) :
    let v : ℝ := ((n - 1 : ℕ) : ℝ)
    let s : ℝ := Real.sqrt ((n : ℝ) / v)
    (n : ℝ) * (optimalConstant n - esseenConstant) ≤
      ((n : ℝ) / v) *
        (esseenConstant / (s + 1) + s / 15 + 2 * s / (25 * Real.sqrt v)) := by
  dsimp only
  set v : ℝ := ((n - 1 : ℕ) : ℝ)
  set s : ℝ := Real.sqrt ((n : ℝ) / v)
  have hm_pos : 0 < n - 1 := by omega
  have hv : 0 < v := Nat.cast_pos.mpr hm_pos
  have hv_sqrt : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_pos1 : 0 < s + 1 := by linarith
  have hs_sq : s ^ 2 = (n : ℝ) / v := Real.sq_sqrt (div_nonneg (Nat.cast_nonneg n) hv.le)
  have hn_sub_v : (n : ℝ) - v = 1 := by
    dsimp [v]
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    ring
  have hs_sub : (n : ℝ) * (s - 1) = ((n : ℝ) / v) / (s + 1) := by
    rw [eq_div_iff hs_pos1.ne']
    calc
      (n : ℝ) * (s - 1) * (s + 1) = (n : ℝ) * (s ^ 2 - 1) := by ring
      _ = (n : ℝ) * ((n : ℝ) / v - 1) := by rw [hs_sq]
      _ = (n : ℝ) * (((n : ℝ) - v) / v) := by
          congr 1; field_simp [hv.ne']
      _ = (n : ℝ) / v := by rw [hn_sub_v, mul_one_div]
  have hrec := optimalConstant_le_smoothing_recurrence hn
  dsimp only at hrec
  have hrec_ce :
      optimalConstant n - esseenConstant ≤
        (s - 1) * esseenConstant +
          Real.sqrt (n : ℝ) / (15 * (v * Real.sqrt v)) +
          2 * Real.sqrt (n : ℝ) / (25 * v ^ 2) := by
    have hmul : s * optimalConstant (n - 1) ≤ s * esseenConstant :=
      mul_le_mul_of_nonneg_left hpred hs_nn
    linarith
  have hmul_n := mul_le_mul_of_nonneg_left hrec_ce (Nat.cast_nonneg n)
  refine hmul_n.trans_eq ?_
  have hs_eq : s = Real.sqrt (n : ℝ) / Real.sqrt v := by
    dsimp [s]
    exact Real.sqrt_div (Nat.cast_nonneg n) v
  have hv_sq_sqrt : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv.le
  have hn_sq_sqrt : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hterm1 : (n : ℝ) * ((s - 1) * esseenConstant) =
      ((n : ℝ) / v) * (esseenConstant / (s + 1)) := by
    calc
      (n : ℝ) * ((s - 1) * esseenConstant) = ((n : ℝ) * (s - 1)) * esseenConstant := by ring
      _ = (((n : ℝ) / v) / (s + 1)) * esseenConstant := by rw [hs_sub]
      _ = ((n : ℝ) / v) * (esseenConstant / (s + 1)) := by ring
  have hterm2 :
      (n : ℝ) * (Real.sqrt (n : ℝ) / (15 * (v * Real.sqrt v))) =
        ((n : ℝ) / v) * (s / 15) := by
    rw [hs_eq]
    field_simp [hv.ne', hv_sqrt.ne']
  have hterm3 :
      (n : ℝ) * (2 * Real.sqrt (n : ℝ) / (25 * v ^ 2)) =
        ((n : ℝ) / v) * (2 * s / (25 * Real.sqrt v)) := by
    rw [hs_eq]
    field_simp [hv.ne', hv_sqrt.ne']
    rw [hv_sq_sqrt]
  linarith [hterm1, hterm2, hterm3]

/-- **Corollary `j:smoothing:entry` (`Entry from a sharp predecessor`, `main.tex` lines 769–781):**
if `n ≥ 40` and `optimalConstant (n - 1) ≤ esseenConstant ≤ optimalConstant n`, then
`0 ≤ n (C_n - C_E) < 1433 / 4875 < 3 / 10`, `C_n < 167 / 400 < 4226 / 10000`,
`n max 0 (C_{n-1} - C_n) = 0`, and every standardized law's same-marginal predecessor
loss `n max 0 (normalizedScore P (n - 1) - C_n)` is zero. -/
theorem smoothing_entry_from_40
    {n : ℕ} (hn : 40 ≤ n)
    (hpred : optimalConstant (n - 1) ≤ esseenConstant)
    (hge : esseenConstant ≤ optimalConstant n) :
    0 ≤ (n : ℝ) * (optimalConstant n - esseenConstant) ∧
      (n : ℝ) * (optimalConstant n - esseenConstant) < 1433 / 4875 ∧
      (n : ℝ) * (optimalConstant n - esseenConstant) < 3 / 10 ∧
      optimalConstant n < 167 / 400 ∧
      optimalConstant n < 4226 / 10000 ∧
      (n : ℝ) * max 0 (optimalConstant (n - 1) - optimalConstant n) = 0 ∧
      (∀ P : ProbabilityMeasure ℝ, StandardizedLaw P →
        (n : ℝ) * max 0 (normalizedScore P (n - 1) - optimalConstant n) = 0) := by
  set v : ℝ := ((n - 1 : ℕ) : ℝ)
  set s : ℝ := Real.sqrt ((n : ℝ) / v)
  have hn2 : 2 ≤ n := by omega
  have hv_ge : (39 : ℝ) ≤ v := by
    dsimp [v]
    have h39 : 39 ≤ n - 1 := by omega
    exact_mod_cast h39
  have hv_pos : 0 < v := by linarith
  have hn_eq_v1 : (n : ℝ) = v + 1 := by
    dsimp [v]
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    ring
  have hratio_le : (n : ℝ) / v ≤ 40 / 39 := by
    rw [hn_eq_v1, div_le_iff₀ hv_pos]
    linarith
  have hv_sqrt_gt : (6 : ℝ) < Real.sqrt v := by
    have h36 : (6 : ℝ) ^ 2 < v := by linarith
    have hv_sq : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv_pos.le
    nlinarith [Real.sqrt_nonneg v]
  have hs_gt_one : 1 < s := by
    dsimp [s]
    have hgt : 1 < (n : ℝ) / v := by rw [hn_eq_v1, one_lt_div hv_pos]; linarith
    have hs_sq : Real.sqrt ((n : ℝ) / v) ^ 2 = (n : ℝ) / v := Real.sq_sqrt (by positivity)
    nlinarith [Real.sqrt_nonneg ((n : ℝ) / v)]
  have hs_lt : s < 51 / 50 := by
    dsimp [s]
    have hlt_sq : (n : ℝ) / v < (51 / 50 : ℝ) ^ 2 := by
      refine hratio_le.trans_lt ?_
      norm_num
    have hs_sq : Real.sqrt ((n : ℝ) / v) ^ 2 = (n : ℝ) / v := Real.sq_sqrt (by positivity)
    nlinarith [Real.sqrt_nonneg ((n : ℝ) / v)]
  have hexc_le := scaled_excess_le_of_pred_le_esseenConstant hn2 hpred
  dsimp only at hexc_le
  have ht1 : esseenConstant / (s + 1) < 41 / 200 := by
    have hs2 : 2 < s + 1 := by linarith
    calc
      esseenConstant / (s + 1) < (41 / 100 : ℝ) / (s + 1) :=
        div_lt_div_of_pos_right esseenConstant_lt_41_div_100 (by linarith)
      _ < (41 / 100 : ℝ) / 2 :=
        div_lt_div_of_pos_left (by norm_num) (by norm_num) hs2
      _ = 41 / 200 := by norm_num
  have ht2 : s / 15 < 17 / 250 := by linarith
  have ht3 : 2 * s / (25 * Real.sqrt v) < 17 / 1250 := by
    have hden_pos : 0 < 25 * Real.sqrt v := by positivity
    rw [div_lt_iff₀ hden_pos]
    nlinarith [hs_lt, hv_sqrt_gt]
  have hbrace_lt :
      esseenConstant / (s + 1) + s / 15 + 2 * s / (25 * Real.sqrt v) <
        41 / 200 + 17 / 250 + 17 / 1250 := by linarith
  have hexc_lt_exact : (n : ℝ) * (optimalConstant n - esseenConstant) < 1433 / 4875 := by
    calc
      (n : ℝ) * (optimalConstant n - esseenConstant) ≤
          ((n : ℝ) / v) *
            (esseenConstant / (s + 1) + s / 15 + 2 * s / (25 * Real.sqrt v)) := hexc_le
      _ < (40 / 39 : ℝ) * (41 / 200 + 17 / 250 + 17 / 1250) := by
          have hbrace_pos : 0 ≤ esseenConstant / (s + 1) + s / 15 + 2 * s / (25 * Real.sqrt v) := by
            have hce := esseenConstant_pos
            positivity
          calc
            ((n : ℝ) / v) * (esseenConstant / (s + 1) + s / 15 + 2 * s / (25 * Real.sqrt v)) ≤
                (40 / 39 : ℝ) * (esseenConstant / (s + 1) + s / 15 + 2 * s / (25 * Real.sqrt v)) :=
              mul_le_mul_of_nonneg_right hratio_le hbrace_pos
            _ < (40 / 39 : ℝ) * (41 / 200 + 17 / 250 + 17 / 1250) :=
              mul_lt_mul_of_pos_left hbrace_lt (by norm_num)
      _ = 1433 / 4875 := by norm_num
  have hexc_lt_three_tenths : (n : ℝ) * (optimalConstant n - esseenConstant) < 3 / 10 :=
    hexc_lt_exact.trans (by norm_num)
  have hnR_ge : (40 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hCn_lt : optimalConstant n < 167 / 400 := by
    have hdiff_lt : optimalConstant n - esseenConstant < (3 / 10 : ℝ) / 40 := by
      have h1 : 40 * (optimalConstant n - esseenConstant) ≤
          (n : ℝ) * (optimalConstant n - esseenConstant) :=
        mul_le_mul_of_nonneg_right hnR_ge (sub_nonneg.mpr hge)
      linarith
    linarith [esseenConstant_lt_41_div_100]
  refine ⟨mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hge),
    hexc_lt_exact, hexc_lt_three_tenths, hCn_lt, hCn_lt.trans (by norm_num), ?_, ?_⟩
  · rw [max_eq_left (by linarith : optimalConstant (n - 1) - optimalConstant n ≤ 0), mul_zero]
  · intro P hP
    have hscore_le : normalizedScore P (n - 1) ≤ optimalConstant n :=
      (normalizedScore_le_optimalConstant hP (n - 1)).trans (hpred.trans hge)
    rw [max_eq_left (by linarith), mul_zero]

/-- Two-predecessor numerical bound `C_{n-1}, C_{n-2} < 4253 / 10000` in
**Corollary `j:smoothing:entry`** (`main.tex`, lines 779–780). -/
theorem smoothing_predecessors_lt_of_le_esseenConstant
    {n : ℕ}
    (hpred1 : optimalConstant (n - 1) ≤ esseenConstant)
    (hpred2 : optimalConstant (n - 2) ≤ esseenConstant) :
    optimalConstant (n - 1) < 4253 / 10000 ∧ optimalConstant (n - 2) < 4253 / 10000 :=
  ⟨hpred1.trans_lt (esseenConstant_lt_41_div_100.trans (by norm_num)),
   hpred2.trans_lt (esseenConstant_lt_41_div_100.trans (by norm_num))⟩

/-- **Lemma `j:smoothing:entry25` (`Loose ceilings after index twenty-four`, `main.tex` lines 806–813):**
if `n ≥ 25` and `optimalConstant (n - 1) ≤ esseenConstant ≤ optimalConstant n`, then
`n (C_n - C_E) < 4177 / 13824 < 303 / 1000`, `C_n < 145873 / 345600 < 423 / 1000`,
and every standardized law's same-marginal predecessor allowance is zero. -/
theorem smoothing_entry_from_25
    {n : ℕ} (hn : 25 ≤ n)
    (hpred : optimalConstant (n - 1) ≤ esseenConstant)
    (hge : esseenConstant ≤ optimalConstant n) :
    (n : ℝ) * (optimalConstant n - esseenConstant) < 4177 / 13824 ∧
      (n : ℝ) * (optimalConstant n - esseenConstant) < 303 / 1000 ∧
      optimalConstant n < 145873 / 345600 ∧
      optimalConstant n < 423 / 1000 ∧
      (∀ P : ProbabilityMeasure ℝ, StandardizedLaw P →
        (n : ℝ) * max 0 (normalizedScore P (n - 1) - optimalConstant n) = 0) := by
  set v : ℝ := ((n - 1 : ℕ) : ℝ)
  set s : ℝ := Real.sqrt ((n : ℝ) / v)
  have hn2 : 2 ≤ n := by omega
  have hv_ge : (24 : ℝ) ≤ v := by
    dsimp [v]
    have h24 : 24 ≤ n - 1 := by omega
    exact_mod_cast h24
  have hv_pos : 0 < v := by linarith
  have hn_eq_v1 : (n : ℝ) = v + 1 := by
    dsimp [v]
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    ring
  have hratio_le : (n : ℝ) / v ≤ 25 / 24 := by
    rw [hn_eq_v1, div_le_iff₀ hv_pos]
    linarith
  have hv_sqrt_gt : (24 / 5 : ℝ) < Real.sqrt v := by
    have hsq : (24 / 5 : ℝ) ^ 2 < v := by norm_num; linarith
    have hv_sq : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv_pos.le
    nlinarith [Real.sqrt_nonneg v]
  have hs_gt_one : 1 < s := by
    dsimp [s]
    have hgt : 1 < (n : ℝ) / v := by rw [hn_eq_v1, one_lt_div hv_pos]; linarith
    have hs_sq : Real.sqrt ((n : ℝ) / v) ^ 2 = (n : ℝ) / v := Real.sq_sqrt (by positivity)
    nlinarith [Real.sqrt_nonneg ((n : ℝ) / v)]
  have hs_lt : s < 49 / 48 := by
    dsimp [s]
    have hlt_sq : (n : ℝ) / v < (49 / 48 : ℝ) ^ 2 := by
      refine hratio_le.trans_lt ?_
      norm_num
    have hs_sq : Real.sqrt ((n : ℝ) / v) ^ 2 = (n : ℝ) / v := Real.sq_sqrt (by positivity)
    nlinarith [Real.sqrt_nonneg ((n : ℝ) / v)]
  have hexc_le := scaled_excess_le_of_pred_le_esseenConstant hn2 hpred
  dsimp only at hexc_le
  have ht1 : esseenConstant / (s + 1) < 41 / 200 := by
    have hs2 : 2 < s + 1 := by linarith
    calc
      esseenConstant / (s + 1) < (41 / 100 : ℝ) / (s + 1) :=
        div_lt_div_of_pos_right esseenConstant_lt_41_div_100 (by linarith)
      _ < (41 / 100 : ℝ) / 2 :=
        div_lt_div_of_pos_left (by norm_num) (by norm_num) hs2
      _ = 41 / 200 := by norm_num
  have ht2 : s / 15 < 49 / 720 := by linarith
  have ht3 : 2 * s / (25 * Real.sqrt v) < 49 / 2880 := by
    have hden_pos : 0 < 25 * Real.sqrt v := by positivity
    rw [div_lt_iff₀ hden_pos]
    nlinarith [hs_lt, hv_sqrt_gt]
  have hbrace_lt :
      esseenConstant / (s + 1) + s / 15 + 2 * s / (25 * Real.sqrt v) <
        41 / 200 + 49 / 720 + 49 / 2880 := by linarith
  have hexc_lt_exact : (n : ℝ) * (optimalConstant n - esseenConstant) < 4177 / 13824 := by
    calc
      (n : ℝ) * (optimalConstant n - esseenConstant) ≤
          ((n : ℝ) / v) *
            (esseenConstant / (s + 1) + s / 15 + 2 * s / (25 * Real.sqrt v)) := hexc_le
      _ < (25 / 24 : ℝ) * (41 / 200 + 49 / 720 + 49 / 2880) := by
          have hbrace_pos : 0 ≤ esseenConstant / (s + 1) + s / 15 + 2 * s / (25 * Real.sqrt v) := by
            have hce := esseenConstant_pos
            positivity
          calc
            ((n : ℝ) / v) * (esseenConstant / (s + 1) + s / 15 + 2 * s / (25 * Real.sqrt v)) ≤
                (25 / 24 : ℝ) * (esseenConstant / (s + 1) + s / 15 + 2 * s / (25 * Real.sqrt v)) :=
              mul_le_mul_of_nonneg_right hratio_le hbrace_pos
            _ < (25 / 24 : ℝ) * (41 / 200 + 49 / 720 + 49 / 2880) :=
              mul_lt_mul_of_pos_left hbrace_lt (by norm_num)
      _ = 4177 / 13824 := by norm_num
  have hnR_ge : (25 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hCn_lt : optimalConstant n < 145873 / 345600 := by
    have hdiff_lt : optimalConstant n - esseenConstant < (4177 / 13824 : ℝ) / 25 := by
      have h1 : 25 * (optimalConstant n - esseenConstant) ≤
          (n : ℝ) * (optimalConstant n - esseenConstant) :=
        mul_le_mul_of_nonneg_right hnR_ge (sub_nonneg.mpr hge)
      linarith
    have hsum_eq : (41 / 100 : ℝ) + (4177 / 13824 : ℝ) / 25 = 145873 / 345600 := by norm_num
    linarith [esseenConstant_lt_41_div_100]
  refine ⟨hexc_lt_exact, hexc_lt_exact.trans (by norm_num),
    hCn_lt, hCn_lt.trans (by norm_num), ?_⟩
  intro P hP
  have hscore_le : normalizedScore P (n - 1) ≤ optimalConstant n :=
    (normalizedScore_le_optimalConstant hP (n - 1)).trans (hpred.trans hge)
  rw [max_eq_left (by linarith), mul_zero]

/-- Direct discharge of the predecessor-loss premise in `RawLeftSupport.lean` under a
sharp predecessor `optimalConstant (n - 1) ≤ esseenConstant ≤ optimalConstant n` (`n ≥ 47`). -/
theorem rawLeft_support_subset_Ioo_of_pred_sharp
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 47 ≤ n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hr : thirdAbsoluteMoment P ≤ 139 / 100) (hb : |signedSecondMoment P| ≤ 43 / 100)
    (hpred : optimalConstant (n - 1) ≤ esseenConstant)
    (hC : esseenConstant ≤ optimalConstant n) :
    (P : Measure ℝ).support ⊆ Set.Ioo (-3) 3 := by
  apply rawLeft_support_subset_Ioo_of_esseen_le hP n hn H hmax hr hb hC
  rw [max_eq_right (by linarith : optimalConstant (n - 1) - optimalConstant n ≤ 0), mul_zero]
  norm_num

/-! ## 5. Weak two-predecessor extension (`Proposition j:local:weak-extension`) -/

/-- **Proposition `j:local:weak-extension` (`Extension from two sharp predecessors`,
`main.tex` lines 1661–1677):**
combining `exists_rawRatio_eq_optimalConstant` (`Theorem j:core:attainment`) and
`smoothing_entry_from_40` (`Corollary j:smoothing:entry`) with the local exclusion on
`43 ≤ n ≤ 46` (`Proposition j:local:finite4346`) and uniform exclusion on `n ≥ 47`
(`Proposition j:local:positive-uniform`) yields `C_{n-1}, C_{n-2} ≤ C_E → C_n ≤ C_E`
for every `n ≥ 43`. Both exclusion premises remain explicit obligations. -/
theorem weakStep_of_local_and_uniform_exclusions
    (h43_46 : ∀ n : ℕ, 43 ≤ n → n ≤ 46 →
      ∀ P : ProbabilityMeasure ℝ, StandardizedLaw P → ∀ H : ℝ,
        Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
          (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n →
        0 < (n : ℝ) * (optimalConstant n - esseenConstant) →
        (n : ℝ) * (optimalConstant n - esseenConstant) ≤ 54 / 100 →
        (n : ℝ) * max 0 (optimalConstant (n - 1) - optimalConstant n) ≤ 19 / 100 →
        optimalConstant n < 4226 / 10000 →
        optimalConstant (n - 1) < 4253 / 10000 →
        optimalConstant (n - 2) < 4253 / 10000 → False)
    (h47 : ∀ n : ℕ, 47 ≤ n →
      ∀ P : ProbabilityMeasure ℝ, StandardizedLaw P → ∀ H : ℝ,
        Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
          (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n →
        0 < (n : ℝ) * (optimalConstant n - esseenConstant) →
        (n : ℝ) * (optimalConstant n - esseenConstant) ≤ 7 / 10 →
        (n : ℝ) * max 0 (optimalConstant (n - 1) - optimalConstant n) ≤ 19 / 100 →
        optimalConstant n < 4247 / 10000 →
        optimalConstant (n - 1) < 4253 / 10000 →
        optimalConstant (n - 2) < 4253 / 10000 → False) :
    ∀ n : ℕ, 43 ≤ n →
      optimalConstant (n - 1) ≤ esseenConstant →
      optimalConstant (n - 2) ≤ esseenConstant →
      optimalConstant n ≤ esseenConstant := by
  intro n hn hpred1 hpred2
  by_contra hgt
  have hlt : esseenConstant < optimalConstant n := lt_of_not_ge hgt
  have hn_pos : 0 < n := by omega
  obtain ⟨P, hP, H, hmax⟩ := exists_rawRatio_eq_optimalConstant n hn_pos
  obtain ⟨_, _, hexc_lt, _, hCn_lt, hloss_zero, _⟩ :=
    smoothing_entry_from_40 (by omega : 40 ≤ n) hpred1 hlt.le
  obtain ⟨hpred1_lt, hpred2_lt⟩ := smoothing_predecessors_lt_of_le_esseenConstant hpred1 hpred2
  have hexc_pos : 0 < (n : ℝ) * (optimalConstant n - esseenConstant) :=
    mul_pos (Nat.cast_pos.mpr hn_pos) (sub_pos.mpr hlt)
  have hloss_le : (n : ℝ) * max 0 (optimalConstant (n - 1) - optimalConstant n) ≤ 19 / 100 := by
    rw [hloss_zero]
    norm_num
  by_cases hn46 : n ≤ 46
  · exact h43_46 n hn hn46 P hP H hmax hexc_pos
      (hexc_lt.le.trans (by norm_num)) hloss_le hCn_lt hpred1_lt hpred2_lt
  · exact h47 n (by omega) P hP H hmax hexc_pos
      (hexc_lt.le.trans (by norm_num)) hloss_le (hCn_lt.trans (by norm_num)) hpred1_lt hpred2_lt

/-- **Section `j:composition` (`Completion of the proof`, `main.tex` lines 1681–1689):**
combining the finite base (`1 ≤ n ≤ 42`), `Proposition j:local:finite4346`,
`Proposition j:local:positive-uniform`, `Corollary j:smoothing:entry`, and the
unconditional fixed-Bernoulli lower limit yields `FullManuscriptStatement`.
The finite base and the two exclusion propositions remain explicit parameters. -/
theorem fullManuscriptStatement_of_base_and_exclusions
    (base : ∀ n : ℕ, 1 ≤ n → n ≤ 42 → optimalConstant n ≤ esseenConstant)
    (h43_46 : ∀ n : ℕ, 43 ≤ n → n ≤ 46 →
      ∀ P : ProbabilityMeasure ℝ, StandardizedLaw P → ∀ H : ℝ,
        Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
          (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n →
        0 < (n : ℝ) * (optimalConstant n - esseenConstant) →
        (n : ℝ) * (optimalConstant n - esseenConstant) ≤ 54 / 100 →
        (n : ℝ) * max 0 (optimalConstant (n - 1) - optimalConstant n) ≤ 19 / 100 →
        optimalConstant n < 4226 / 10000 →
        optimalConstant (n - 1) < 4253 / 10000 →
        optimalConstant (n - 2) < 4253 / 10000 → False)
    (h47 : ∀ n : ℕ, 47 ≤ n →
      ∀ P : ProbabilityMeasure ℝ, StandardizedLaw P → ∀ H : ℝ,
        Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
          (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n →
        0 < (n : ℝ) * (optimalConstant n - esseenConstant) →
        (n : ℝ) * (optimalConstant n - esseenConstant) ≤ 7 / 10 →
        (n : ℝ) * max 0 (optimalConstant (n - 1) - optimalConstant n) ≤ 19 / 100 →
        optimalConstant n < 4247 / 10000 →
        optimalConstant (n - 1) < 4253 / 10000 →
        optimalConstant (n - 2) < 4253 / 10000 → False) :
    FullManuscriptStatement :=
  fullManuscriptStatement_of_base_and_weak_step base
    (weakStep_of_local_and_uniform_exclusions h43_46 h47)

end BerryEsseen
