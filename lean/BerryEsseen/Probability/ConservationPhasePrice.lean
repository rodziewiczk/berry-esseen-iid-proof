module

public import BerryEsseen.Probability.OptimizerConservation
public import BerryEsseen.Analysis.BinaryHigherMoments

/-!
# The actual conservation sign license and phase price

The first-pass upper bound on the actual remainder is still a hypothesis.
Conservation itself is proved for the actual optimizer. The generic scalar
feedback theorem is reused only after that premise has been discharged.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory

namespace BerryEsseen

/-- A first-pass strict remainder bound licenses the sign of gamma+3J.
This implication itself does not need C_n >= C_E. -/
theorem conservation_sign_license_of_attains
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 0 < n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hfirst : conservationRemainder P n H (optimalConstant n) <
      (n : ℝ) * optimalConstant n * thirdAbsoluteMoment P) :
    0 < thirdSignedMoment P + 3 * supportGapJ P := by
  have hc := conservation_identity_of_attains hP n hn H hmax
  have hL : 0 ≤ (n : ℝ) * Real.sqrt (n : ℝ) * contactGapL P n H := by
    positivity [hP.contactGapL_nonneg n H]
  have ht : 0 < (n : ℝ) * gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) *
      (thirdSignedMoment P + 3 * supportGapJ P) := by linarith
  exact (mul_pos_iff_of_pos_left
    (mul_pos (Nat.cast_pos.mpr hn) (gaussianPDFReal_pos 0 1 _ (by norm_num)))).mp ht

/-- `j:core:phase-price` for the actual optimizer. The strict raw-remainder
bound remains visible; phase removal is not valid without its sign license. -/
theorem conservation_phase_price_of_attains
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 0 < n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hfirst : conservationRemainder P n H (optimalConstant n) <
      (n : ℝ) * optimalConstant n * thirdAbsoluteMoment P) :
    (n : ℝ) * (optimalConstant n - esseenConstant) * thirdAbsoluteMoment P +
      (n : ℝ) * gaussianPDFReal 0 1 0 * supportGapDefect P / 6 +
      (n : ℝ) * Real.sqrt (n : ℝ) * contactGapL P n H ≤
        conservationRemainder P n H (optimalConstant n) := by
  have hG := conservation_sign_license_of_attains hP n hn H hmax hfirst
  have hphi : gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) ≤ gaussianPDFReal 0 1 0 :=
    (gaussianPDFReal_bounds_of_abs_le (le_refl |H / Real.sqrt (n : ℝ)|)).2
  have heq : conservationRemainder P n H (optimalConstant n) -
      ((n : ℝ) * (optimalConstant n - esseenConstant) * thirdAbsoluteMoment P +
        (n : ℝ) * gaussianPDFReal 0 1 0 * supportGapDefect P / 6 +
        (n : ℝ) * Real.sqrt (n : ℝ) * contactGapL P n H) =
      (n : ℝ) * (gaussianPDFReal 0 1 0 - gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ))) *
        (thirdSignedMoment P + 3 * supportGapJ P) / 6 := by
    rw [conservation_identity_of_attains hP n hn H hmax, esseenConstant_eq_phi0]
    dsimp [supportGapDefect, GapFamily.defect, supportGapJ]
    ring
  apply sub_nonneg.mp
  rw [heq]
  positivity [sub_nonneg.mpr hphi]

/-- The existing numerical feedback interface applied to the actual remainder.
The first-pass numerical bounds are explicit; conservation is no longer a
supplied hypothesis. -/
theorem conservation_feedback_values_of_attains
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 0 < n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hC : esseenConstant ≤ optimalConstant n) {N T V : ℝ}
    (hN : 0 < N) (hNn : N ≤ (n : ℝ))
    (hRT : conservationRemainder P n H (optimalConstant n) < T)
    (hTN : T ≤ (2 / 5 : ℝ) * N) :
    0 < esseenConstant * thirdAbsoluteMoment P - gaussianPDFReal 0 1 0 * supportGapDefect P / 6 ∧
    (n : ℝ) * (optimalConstant n - esseenConstant) * thirdAbsoluteMoment P +
      (n : ℝ) * gaussianPDFReal 0 1 0 * supportGapDefect P / 6 +
      (n : ℝ) * Real.sqrt (n : ℝ) * contactGapL P n H ≤
        conservationRemainder P n H (optimalConstant n) ∧
    (n : ℝ) * supportGapDefect P < 15000 * T / 997 ∧
    supportGapDefect P < 15000 * T / (997 * N) ∧
    (997 / 2500 : ℝ) * (1 - 5 * T / (2 * N)) <
      gaussianPDFReal 0 1 0 * Real.exp (-(H^2 / (2 * (n : ℝ)))) ∧
    (conservationRemainder P n H (optimalConstant n) / thirdAbsoluteMoment P < V →
      optimalConstant n < esseenConstant + V / N) := by
  have hc := conservation_positive_identity_of_attains hP n hn H hmax
  have hc' : conservationRemainder P n H (optimalConstant n) =
      (n : ℝ) * (optimalConstant n - esseenConstant) * thirdAbsoluteMoment P +
      (n : ℝ) * esseenConstant * thirdAbsoluteMoment P *
        (1 - Real.exp (-(H^2 / (2 * (n : ℝ))))) +
      (n : ℝ) * gaussianPDFReal 0 1 0 * Real.exp (-(H^2 / (2 * (n : ℝ)))) *
        supportGapDefect P / 6 + (n : ℝ) ^ (3 / 2 : ℝ) * contactGapL P n H := by
    rwa [rpow_three_halves_eq_mul_sqrt (Nat.cast_nonneg n)]
  have h := sign_license_and_feedback_values hc' hC hP.thirdAbsoluteMoment_ge_one
    (by positivity : 0 ≤ H^2 / (2 * (n : ℝ))) hP.supportGapDefect_nonneg
    (hP.contactGapL_nonneg n H) hN hNn hRT hTN (V := V)
  simpa only [rpow_three_halves_eq_mul_sqrt (Nat.cast_nonneg n)] using h

end BerryEsseen
