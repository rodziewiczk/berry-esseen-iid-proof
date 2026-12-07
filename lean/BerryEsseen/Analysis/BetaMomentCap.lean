module

public import BerryEsseen.Analysis.HankelAndCubicLoss

/-!
# A signed-second-moment cap from an actual third-moment ceiling

The existing moment inequality gives a bound on beta without a central gap
or a higher-moment hypothesis. The strict polynomial comparison is a numerical
input to the general criterion; the rho <= 37/20 specialization discharges it
exactly. Neither result acquires the incoming rho ceiling.
-/

@[expose] public section
noncomputable section
open MeasureTheory

namespace BerryEsseen

/-- A strict beta cap obtained from the actual-law rho-beta inequality.
The denominator is proved positive before clearing it and squaring. -/
theorem StandardizedLaw.abs_signedSecondMoment_lt_of_rho_le
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {r b : ℝ}
    (hrho : thirdAbsoluteMoment P ≤ r) (hb : b ∈ Set.Ico (0 : ℝ) 1)
    (hgap : r ^ 2 * (1 - b ^ 2) < (1 + b ^ 2) ^ 2) :
    |signedSecondMoment P| < b := by
  let beta := signedSecondMoment P
  have hbeta : |beta| < 1 := hP.abs_signedSecondMoment_lt_one
  have hden : 0 < 1 - beta ^ 2 := by
    nlinarith [sq_abs beta, abs_nonneg beta]
  have hroot : 0 < Real.sqrt (1 - beta ^ 2) := Real.sqrt_pos.mpr hden
  have hr : 0 ≤ r := by linarith [hP.thirdAbsoluteMoment_ge_one]
  have hlin : 1 + beta ^ 2 ≤ r * Real.sqrt (1 - beta ^ 2) :=
    (div_le_iff₀ hroot).mp (hP.rho_ge_of_beta.trans hrho)
  have hsq := pow_le_pow_left₀ (show 0 ≤ 1 + beta ^ 2 by positivity) hlin 2
  rw [mul_pow, Real.sq_sqrt hden.le] at hsq
  by_contra hnot
  have hbb : b ^ 2 ≤ beta ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ hb.1 (le_of_not_gt hnot) 2
  have hrr : 0 ≤ r ^ 2 := by simpa only [pow_two] using mul_nonneg hr hr
  have hfactor : 0 ≤ 2 + beta ^ 2 + b ^ 2 + r ^ 2 := by
    nlinarith [sq_nonneg beta, sq_nonneg b]
  have hmono := mul_nonneg (sub_nonneg.mpr hbb) hfactor
  have hid : ((1 + beta ^ 2) ^ 2 - r ^ 2 * (1 - beta ^ 2)) -
      ((1 + b ^ 2) ^ 2 - r ^ 2 * (1 - b ^ 2)) =
      (beta ^ 2 - b ^ 2) * (2 + beta ^ 2 + b ^ 2 + r ^ 2) := by ring
  nlinarith only [hsq, hgap, hid, hmono]

/-- Exact coarse-cell beta cap; the squared-comparison margin is
3761/80000. Standardization and rho<=37/20 are the only inputs. -/
theorem StandardizedLaw.abs_signedSecondMoment_lt_thirteen_twentieths
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hrho : thirdAbsoluteMoment P ≤ 37 / 20) :
    |signedSecondMoment P| < 13 / 20 := by
  exact hP.abs_signedSecondMoment_lt_of_rho_le hrho (by norm_num) (by norm_num)

end BerryEsseen
