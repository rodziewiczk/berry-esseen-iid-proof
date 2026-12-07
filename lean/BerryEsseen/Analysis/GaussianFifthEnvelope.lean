module

public import BerryEsseen.Analysis.GaussianFifthExpansion
public import BerryEsseen.Analysis.GaussianHermiteEnvelope
public import BerryEsseen.Analysis.GaussianSupportEnvelope

/-!
# The fifth-order Gaussian envelope in predecessor coordinates

The Taylor remainder controls the difference from the Hermite main term.
The Hermite estimates treat the two displacement signs separately, with all
coefficient hypotheses evaluated at the absolute displacement. An exact
scale identity then returns to the original natural-index Gaussian term.
-/

@[expose] public section
noncomputable section
open ProbabilityTheory

namespace BerryEsseen

/-- The completed-square target, with the denominator retaining its sign.
Its positivity hypothesis is stated explicitly in every envelope theorem. -/
def gaussianFifthT (v u : ℝ) : ℝ :=
  gaussianFifthA u - 3 * gaussianFifthD v u +
    9 * (gaussianFifthB v u) ^ 2 /
      (4 * (gaussianFifthA u - 15 * gaussianFifthD v u / 2))

/-- Both displacement signs obey the same scalar Hermite envelope. For a
negative displacement the odd A,D coefficients reverse sign, while B does not. -/
theorem gaussianFifthMain_le_hermite (v H t : ℝ)
    (hA : 0 ≤ gaussianFifthA |t|)
    (hB : 0 ≤ gaussianFifthB v |t|)
    (hD : 0 ≤ gaussianFifthD v |t|)
    (hW : 0 < gaussianFifthA |t| - 15 * gaussianFifthD v |t| / 2)
    (hT : gaussianFifthA |t| / 2 + 2 * gaussianFifthB v |t| +
      3 * gaussianFifthD v |t| ≤ gaussianFifthT v |t|) :
    gaussianFifthMain v H t ≤ gaussianPDFReal 0 1 0 * gaussianFifthT v |t| := by
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht] at hA hB hD hW hT ⊢
    have hp := gaussian_hermite_positive_le hA hB hD hW
      (show gaussianFifthA t / 2 + 2 * gaussianFifthB v t + 3 * gaussianFifthD v t ≤
        gaussianFifthA t - 3 * gaussianFifthD v t + 9 * (gaussianFifthB v t)^2 /
          (4 * (gaussianFifthA t - 15 * gaussianFifthD v t / 2)) from hT)
      (H / Real.sqrt v)
    convert hp using 1
    · unfold gaussianFifthMain gaussianDensityD2
      ring
    · rfl
  · have hneg : t < 0 := lt_of_not_ge ht
    have hrefl : t = -|t| := by rw [abs_of_neg hneg]; ring
    have hm : gaussianFifthMain v H t =
        gaussianFifthA |t| * ((H / Real.sqrt v)^2 - 1) *
          gaussianPDFReal 0 1 (H / Real.sqrt v) +
        gaussianFifthB v |t| * gaussianDensityD3 (H / Real.sqrt v) +
        gaussianFifthD v |t| * gaussianDensityD4 (H / Real.sqrt v) := by
      calc
        _ = gaussianFifthMain v H (-|t|) := congrArg (gaussianFifthMain v H) hrefl
        _ = _ := by
          unfold gaussianFifthMain gaussianFifthA gaussianFifthB gaussianFifthD
            gaussianDensityD2
          ring
    rw [hm]
    exact gaussian_hermite_negative_le hA hB hD hT (H / Real.sqrt v)

/-- The analytic fifth-order envelope at every positive predecessor variance.
Only t²≥1 is needed for the Taylor error budget in this intermediate form. -/
theorem gaussianFifthNormalized_le_envelope {v : ℝ} (hv : 0 < v) (H t : ℝ)
    (ht : 1 ≤ t ^ 2)
    (hA : 0 ≤ gaussianFifthA |t|)
    (hB : 0 ≤ gaussianFifthB v |t|)
    (hD : 0 ≤ gaussianFifthD v |t|)
    (hW : 0 < gaussianFifthA |t| - 15 * gaussianFifthD v |t| / 2)
    (hT : gaussianFifthA |t| / 2 + 2 * gaussianFifthB v |t| +
      3 * gaussianFifthD v |t| ≤ gaussianFifthT v |t|) :
    gaussianFifthNormalized v H t ≤
      gaussianPDFReal 0 1 0 * gaussianFifthT v |t| + gaussianFifthError v |t| := by
  have hr := (abs_le.mp (abs_gaussianFifthNormalized_sub_main_le hv H t ht)).2
  have hm := gaussianFifthMain_le_hermite v H t hA hB hD hW hT
  linarith only [hr, hm]

/-- Exact conversion to the original Gaussian term. The factor is s_n³,
and the variance in the normalized expression is the real number n−1. -/
theorem predecessorGaussianTerm_eq_fifthNormalized
    (n : ℕ) (hn : 2 ≤ n) (H t : ℝ) :
    predecessorGaussianTerm n H t = (supportScale (n : ℝ)) ^ 3 *
      gaussianFifthNormalized ((n : ℝ) - 1) H t := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hv : (0 : ℝ) < (n : ℝ) - 1 :=
    sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))
  have hs : 0 < Real.sqrt ((n : ℝ) - 1) := Real.sqrt_pos.mpr hv
  have hscale : (supportScale (n : ℝ)) ^ 3 *
      (((n : ℝ) - 1) * Real.sqrt ((n : ℝ) - 1)) = (n : ℝ) * Real.sqrt (n : ℝ) := by
    unfold supportScale
    rw [Real.sqrt_div hn0.le, div_pow]
    rw [show Real.sqrt (n : ℝ)^3 = (n : ℝ)*Real.sqrt (n : ℝ) by
      rw [pow_succ, Real.sq_sqrt hn0.le]]
    rw [show Real.sqrt ((n : ℝ)-1)^3 = ((n : ℝ)-1)*Real.sqrt ((n : ℝ)-1) by
      rw [pow_succ, Real.sq_sqrt hv.le]]
    exact div_mul_cancel₀ _ (mul_ne_zero hv.ne' hs.ne')
  rw [predecessorGaussianTerm_eq_scaled n hn H t]
  unfold gaussianScaledContactTerm gaussianFifthNormalized
  rw [sub_add_cancel]
  rw [← mul_assoc, hscale]

/-- Manuscript `j:local:support:envelope(iii)`, uniformly in the raw threshold
H and both signs of t. All scalar sign and target-dominance hypotheses are
retained; no law, support, attainment or numerical-input premise is required. -/
theorem predecessorGaussianTerm_le_fifth_envelope
    (n : ℕ) (hn : 2 ≤ n) (H t : ℝ)
    (hu : Real.sqrt 3 < |t|)
    (hA : 0 ≤ gaussianFifthA |t|)
    (hB : 0 ≤ gaussianFifthB ((n : ℝ) - 1) |t|)
    (hD : 0 ≤ gaussianFifthD ((n : ℝ) - 1) |t|)
    (hW : 0 < gaussianFifthA |t| - 15 * gaussianFifthD ((n : ℝ) - 1) |t| / 2)
    (hT : gaussianFifthA |t| / 2 + 2 * gaussianFifthB ((n : ℝ) - 1) |t| +
      3 * gaussianFifthD ((n : ℝ) - 1) |t| ≤ gaussianFifthT ((n : ℝ) - 1) |t|) :
    predecessorGaussianTerm n H t ≤ (supportScale (n : ℝ)) ^ 3 *
      (gaussianPDFReal 0 1 0 * gaussianFifthT ((n : ℝ) - 1) |t| +
        gaussianFifthError ((n : ℝ) - 1) |t|) := by
  have hv : (0 : ℝ) < (n : ℝ) - 1 :=
    sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))
  have ht : 1 ≤ t ^ 2 := by
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have hp := Real.sqrt_nonneg (3 : ℝ)
    nlinarith [sq_abs t]
  rw [predecessorGaussianTerm_eq_fifthNormalized n hn H t]
  exact mul_le_mul_of_nonneg_left
    (gaussianFifthNormalized_le_envelope hv H t ht hA hB hD hW hT)
    (pow_nonneg (Real.sqrt_nonneg _) 3)

end BerryEsseen
