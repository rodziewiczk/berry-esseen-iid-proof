module

public import BerryEsseen.Analysis.GaussianFifthEnvelope

/-!
# Freezing the fifth-order Gaussian envelope over an index band

The favorable term uses a lower bound `Dminus` for the actual coefficient D;
the adverse terms use upper bounds `Bplus,Dplus`. The frozen completed-square
target may satisfy the outer/negative-branch guard even when the actual target
does not. We therefore assemble the central, outer and negative branches anew,
then reuse the exact Taylor remainder and natural-index scaling.
-/

@[expose] public section
noncomputable section
open ProbabilityTheory

namespace BerryEsseen

/-- Target obtained by freezing the favorable and adverse coefficients at
possibly different ends of an index band. Its denominator must be positive. -/
def gaussianFrozenT (A Bplus Dminus Dplus : ℝ) : ℝ :=
  A - 3 * Dminus + 9 * Bplus ^ 2 / (4 * (A - 15 * Dplus / 2))

/-- The positive-displacement branch permits any target above both its
central completed square and its outer estimate. No lower guard on the
actual completed-square target is assumed. -/
theorem gaussian_hermite_positive_target_le {A B D T : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hW : 0 < A - 15 * D / 2)
    (hcentral : A - 3 * D + 9 * B ^ 2 / (4 * (A - 15 * D / 2)) ≤ T)
    (houter : 2 * B + 3 * D ≤ T) (z : ℝ) :
    A * (1 - z ^ 2) * gaussianPDFReal 0 1 z + B * gaussianDensityD3 z -
      D * gaussianDensityD4 z ≤ gaussianPDFReal 0 1 0 * T := by
  by_cases hz : |z| ≤ 1
  · exact (gaussian_hermite_positive_inner_le hA hB hD hW hz).trans
      (mul_le_mul_of_nonneg_left hcentral (gaussianPDFReal_nonneg _ _ _))
  have hsq : 1 ≤ z ^ 2 := by
    have habs : 1 < |z| := lt_of_not_ge hz
    nlinarith [sq_abs z, abs_nonneg z]
  have hfirst : A * (1 - z ^ 2) * gaussianPDFReal 0 1 z ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hA (by linarith))
      (gaussianPDFReal_nonneg _ _ _)
  have hd3 : gaussianDensityD3 z ≤ 2 * gaussianPDFReal 0 1 0 := by
    have h := (le_abs_self (gaussianDensityD3 z)).trans (abs_gaussianDensityD3_le z)
    nlinarith only [h, gaussianPDFReal_nonneg (0 : ℝ) 1 0]
  have hsecond := mul_le_mul_of_nonneg_left hd3 hB
  have hthird := mul_le_mul_of_nonneg_left
    ((neg_le_abs (gaussianDensityD4 z)).trans (abs_gaussianDensityD4_le z)) hD
  calc
    _ ≤ gaussianPDFReal 0 1 0 * (2 * B + 3 * D) := by
      nlinarith only [hfirst, hsecond, hthird]
    _ ≤ gaussianPDFReal 0 1 0 * T :=
      mul_le_mul_of_nonneg_left houter (gaussianPDFReal_nonneg _ _ _)

/-- The frozen completed square bounds the actual central target. This uses
separate comparisons of the favorable term, numerator and positive denominator;
it makes no monotonicity claim about the whole expression as a function of D. -/
theorem gaussian_completedSquare_le_frozen
    {A B D Bplus Dminus Dplus : ℝ}
    (hB0 : 0 ≤ B) (hB : B ≤ Bplus)
    (hDlo : Dminus ≤ D) (hDhi : D ≤ Dplus)
    (hW : 0 < A - 15 * Dplus / 2) :
    A - 3 * D + 9 * B ^ 2 / (4 * (A - 15 * D / 2)) ≤
      gaussianFrozenT A Bplus Dminus Dplus := by
  have hWa : 0 < A - 15 * D / 2 := by linarith
  have hden : 4 * (A - 15 * Dplus / 2) ≤ 4 * (A - 15 * D / 2) := by linarith
  have hnum : 9 * B ^ 2 ≤ 9 * Bplus ^ 2 := by nlinarith
  have hfrac : 9 * B ^ 2 / (4 * (A - 15 * D / 2)) ≤
      9 * Bplus ^ 2 / (4 * (A - 15 * Dplus / 2)) := by
    calc
      _ ≤ 9 * Bplus ^ 2 / (4 * (A - 15 * D / 2)) :=
        div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ 9 * Bplus ^ 2 / (4 * (A - 15 * Dplus / 2)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  unfold gaussianFrozenT
  linarith only [hDlo, hfrac]

/-- Positive-displacement Hermite bound under the frozen coefficient guard. -/
theorem gaussian_hermite_positive_frozen_le
    {A B D Bplus Dminus Dplus : ℝ}
    (hA : 0 ≤ A) (hB0 : 0 ≤ B) (hB : B ≤ Bplus)
    (hDm : 0 ≤ Dminus) (hDlo : Dminus ≤ D) (hDhi : D ≤ Dplus)
    (hW : 0 < A - 15 * Dplus / 2)
    (hT : A / 2 + 2 * Bplus + 3 * Dplus ≤ gaussianFrozenT A Bplus Dminus Dplus)
    (z : ℝ) :
    A * (1 - z ^ 2) * gaussianPDFReal 0 1 z + B * gaussianDensityD3 z -
      D * gaussianDensityD4 z ≤
      gaussianPDFReal 0 1 0 * gaussianFrozenT A Bplus Dminus Dplus := by
  apply gaussian_hermite_positive_target_le hA hB0 (hDm.trans hDlo)
    (by linarith) (gaussian_completedSquare_le_frozen hB0 hB hDlo hDhi hW)
  linarith only [hA, hB, hDhi, hT]

/-- Both displacement signs satisfy the frozen Hermite estimate. The odd
coefficients reverse sign under reflection; the even coefficient does not. -/
theorem gaussianFifthMain_le_frozen (v H t Bplus Dminus Dplus : ℝ)
    (hA : 0 ≤ gaussianFifthA |t|)
    (hB0 : 0 ≤ gaussianFifthB v |t|)
    (hB : gaussianFifthB v |t| ≤ Bplus)
    (hDm : 0 ≤ Dminus)
    (hDlo : Dminus ≤ gaussianFifthD v |t|)
    (hDhi : gaussianFifthD v |t| ≤ Dplus)
    (hW : 0 < gaussianFifthA |t| - 15 * Dplus / 2)
    (hT : gaussianFifthA |t| / 2 + 2 * Bplus + 3 * Dplus ≤
      gaussianFrozenT (gaussianFifthA |t|) Bplus Dminus Dplus) :
    gaussianFifthMain v H t ≤
      gaussianPDFReal 0 1 0 * gaussianFrozenT (gaussianFifthA |t|) Bplus Dminus Dplus := by
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht] at hA hB0 hB hDlo hDhi hW hT ⊢
    have hp := gaussian_hermite_positive_frozen_le hA hB0 hB hDm hDlo hDhi hW hT
      (H / Real.sqrt v)
    convert hp using 1
    unfold gaussianFifthMain gaussianDensityD2
    ring
  · have hneg : t < 0 := lt_of_not_ge ht
    have hrefl : t = -|t| := by rw [abs_of_neg hneg]; ring
    have hm : gaussianFifthMain v H t =
        gaussianFifthA |t| * ((H / Real.sqrt v)^2 - 1) * gaussianPDFReal 0 1 (H / Real.sqrt v) +
        gaussianFifthB v |t| * gaussianDensityD3 (H / Real.sqrt v) +
        gaussianFifthD v |t| * gaussianDensityD4 (H / Real.sqrt v) := by
      calc
        _ = gaussianFifthMain v H (-|t|) := congrArg (gaussianFifthMain v H) hrefl
        _ = _ := by
          unfold gaussianFifthMain gaussianFifthA gaussianFifthB gaussianFifthD gaussianDensityD2
          ring
    rw [hm]
    apply gaussian_hermite_negative_le hA hB0 (hDm.trans hDlo)
    linarith only [hB, hDhi, hT]

/-- The frozen Hermite target and the already proved exact Taylor error
give an envelope at every positive predecessor variance. -/
theorem gaussianFifthNormalized_le_frozen_envelope {v : ℝ} (hv : 0 < v)
    (H t Bplus Dminus Dplus : ℝ) (ht : 1 ≤ t ^ 2)
    (hA : 0 ≤ gaussianFifthA |t|)
    (hB0 : 0 ≤ gaussianFifthB v |t|)
    (hB : gaussianFifthB v |t| ≤ Bplus)
    (hDm : 0 ≤ Dminus)
    (hDlo : Dminus ≤ gaussianFifthD v |t|)
    (hDhi : gaussianFifthD v |t| ≤ Dplus)
    (hW : 0 < gaussianFifthA |t| - 15 * Dplus / 2)
    (hT : gaussianFifthA |t| / 2 + 2 * Bplus + 3 * Dplus ≤
      gaussianFrozenT (gaussianFifthA |t|) Bplus Dminus Dplus) :
    gaussianFifthNormalized v H t ≤
      gaussianPDFReal 0 1 0 * gaussianFrozenT (gaussianFifthA |t|) Bplus Dminus Dplus +
        gaussianFifthError v |t| := by
  have hr := (abs_le.mp (abs_gaussianFifthNormalized_sub_main_le hv H t ht)).2
  have hm := gaussianFifthMain_le_frozen v H t Bplus Dminus Dplus
    hA hB0 hB hDm hDlo hDhi hW hT
  linarith only [hr, hm]

/-- Frozen fifth-order Gaussian envelope for natural sample indices.
This is an upper bound for all raw H and both signs of t; no probability-law
or analytic-provider hypothesis is used. -/
theorem predecessorGaussianTerm_le_frozen_envelope
    (n : ℕ) (hn : 2 ≤ n) (H t Bplus Dminus Dplus : ℝ) (ht : 1 ≤ t ^ 2)
    (hA : 0 ≤ gaussianFifthA |t|)
    (hB0 : 0 ≤ gaussianFifthB ((n : ℝ) - 1) |t|)
    (hB : gaussianFifthB ((n : ℝ) - 1) |t| ≤ Bplus)
    (hDm : 0 ≤ Dminus)
    (hDlo : Dminus ≤ gaussianFifthD ((n : ℝ) - 1) |t|)
    (hDhi : gaussianFifthD ((n : ℝ) - 1) |t| ≤ Dplus)
    (hW : 0 < gaussianFifthA |t| - 15 * Dplus / 2)
    (hT : gaussianFifthA |t| / 2 + 2 * Bplus + 3 * Dplus ≤
      gaussianFrozenT (gaussianFifthA |t|) Bplus Dminus Dplus) :
    predecessorGaussianTerm n H t ≤ (supportScale (n : ℝ)) ^ 3 *
      (gaussianPDFReal 0 1 0 * gaussianFrozenT (gaussianFifthA |t|) Bplus Dminus Dplus +
        gaussianFifthError ((n : ℝ) - 1) |t|) := by
  have hv : (0 : ℝ) < (n : ℝ) - 1 :=
    sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))
  rw [predecessorGaussianTerm_eq_fifthNormalized n hn H t]
  exact mul_le_mul_of_nonneg_left
    (gaussianFifthNormalized_le_frozen_envelope hv H t Bplus Dminus Dplus ht
      hA hB0 hB hDm hDlo hDhi hW hT)
    (pow_nonneg (Real.sqrt_nonneg _) 3)

end BerryEsseen
