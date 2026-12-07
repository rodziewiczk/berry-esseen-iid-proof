module

public import BerryEsseen.Probability.UnlicensedRemainderCell

/-!
# From a strict first-pass cell bound to actual defect and gap conclusions

The incoming support/moment/Fourier bounds and a strict complete corner cap
remain hypotheses. Conservation and the sign license are derived for the
actual attaining law. In particular, no central gap is assumed to prove the
first-pass cell that will construct it.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

/-- All six feedback conclusions with the actual remainder ceiling discharged
by the unlicensed cell theorem. The strict corner cap remains explicit. -/
theorem conservation_feedback_of_unlicensedCell
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 0 < n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hC : esseenConstant ≤ optimalConstant n)
    {R b gammaLower M k_l k_u KF sF c₀ c₁ r₀ r₁ N T : ℝ}
    (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R) (hR6 : R ≤ 6)
    (hb : |signedSecondMoment P| ≤ b) (hgamma : gammaLower ≤ thirdSignedMoment P)
    (hM : fourthMoment P ≤ M) (hkl : k_l ≤ k1Moment P) (hku : k1Moment P ≤ k_u)
    (hc₀ : 1 / 5 < c₀) (hc : c₀ ≤ optimalConstant n) (hc₁ : optimalConstant n ≤ c₁)
    (hr₀ : 0 < r₀) (hr : r₀ ≤ thirdAbsoluteMoment P) (hr₁ : thirdAbsoluteMoment P ≤ r₁)
    (hE : |fourierRemainderE P n H| ≤ KF + sF * |H|)
    (hN : 0 < N) (hNn : N ≤ (n : ℝ))
    (hcap : unlicensedCellCap b gammaLower M k_l k_u KF sF c₀ c₁ r₀ r₁ < T)
    (hTN : T ≤ (2/5)*N) (V : ℝ) :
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
  have hRcap := hP.conservationRemainder_le_unlicensedCell n H (optimalConstant n)
    hR hR6 hb hgamma hM hkl hku hc₀ hc hc₁ hr₀ hr hr₁ hE
  exact conservation_feedback_values_of_attains hP n hn H hmax hC hN hNn
    (hRcap.trans_lt hcap) hTN

/-- A sufficiently small strict first-pass cap constructs the actual central
gap and its width/inward bounds. The numerical cap must still be verified. -/
theorem central_gap_of_unlicensedCell
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 0 < n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hC : esseenConstant ≤ optimalConstant n)
    {R b gammaLower M k_l k_u KF sF c₀ c₁ r₀ r₁ N T : ℝ}
    (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R) (hR6 : R ≤ 6)
    (hb : |signedSecondMoment P| ≤ b) (hgamma : gammaLower ≤ thirdSignedMoment P)
    (hM : fourthMoment P ≤ M) (hkl : k_l ≤ k1Moment P) (hku : k1Moment P ≤ k_u)
    (hc₀ : 1 / 5 < c₀) (hc : c₀ ≤ optimalConstant n) (hc₁ : optimalConstant n ≤ c₁)
    (hr₀ : 0 < r₀) (hr : r₀ ≤ thirdAbsoluteMoment P) (hr₁ : thirdAbsoluteMoment P ≤ r₁)
    (hE : |fourierRemainderE P n H| ≤ KF + sF * |H|)
    (hN : 0 < N) (hNn : N ≤ (n : ℝ))
    (hcap : unlicensedCellCap b gammaLower M k_l k_u KF sF c₀ c₁ r₀ r₁ < T)
    (hsmall : 15000*T ≤ 1994*N) :
    supportGapDefect P < 2 ∧
    ∃ g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right ∧
      Real.sqrt (2-supportGapDefect P) ≤ g.right-g.left ∧
      centralTPos P g.right + centralTNeg P (-g.left) ≤ supportGapDefect P/2 := by
  have hTN : T ≤ (2/5)*N := by nlinarith
  have hfeedback := conservation_feedback_of_unlicensedCell hP n hn H hmax hC
    hR hR6 hb hgamma hM hkl hku hc₀ hc hc₁ hr₀ hr hr₁ hE hN hNn hcap hTN 0
  have hlimit : 15000*T/(997*N) ≤ 2 := by
    apply (div_le_iff₀ (show 0 < 997*N by positivity)).mpr
    nlinarith
  have hD : supportGapDefect P < 2 := hfeedback.2.2.2.1.trans_le hlimit
  exact ⟨hD, hP.exists_central_gap_of_supportGapDefect_le_two hD.le⟩

end BerryEsseen
