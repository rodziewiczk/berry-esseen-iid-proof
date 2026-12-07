module

public import BerryEsseen.Probability.SignedRemainderBounds
public import BerryEsseen.Probability.JointConstantEnvelope
public import BerryEsseen.Analysis.SignedMomentFeasibility

/-!
# Actual remainder bounds on a signed moment box

The input box contains the moments of one actual standardized law. Its signed
product endpoints give the K1 interval and a lower bound on |gamma-rho*beta|.
The latter supplies a proved cubic-loss floor. Radial pricing supplies M4.
The resulting cap is uniform on the box, without a central gap or a density
floor. Support, box membership, curvature positivity and Fourier estimates
remain explicit inputs; this module does not construct a covering certificate.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

/-- Distance from zero to the outward interval for gamma-rho*beta. -/
def signedCellDefectLower (r₀ r₁ b₀ b₁ g₀ g₁ : ℝ) : ℝ :=
  intervalAbsLower (g₀-signedRhoBetaUpper r₀ r₁ b₁)
    (g₁-signedRhoBetaLower r₀ r₁ b₀)

/-- The same signed box controls the actual moment defect, including boxes
crossing zero and singleton boxes. -/
theorem signedCellDefectLower_le_abs
    {r₀ r₁ b₀ b₁ g₀ g₁ rho beta gamma : ℝ}
    (hr₀ : 0 ≤ r₀) (hr : rho ∈ Icc r₀ r₁)
    (hb : beta ∈ Icc b₀ b₁) (hg : gamma ∈ Icc g₀ g₁) :
    signedCellDefectLower r₀ r₁ b₀ b₁ g₀ g₁ ≤ |gamma-rho*beta| := by
  have hp := mul_mem_Icc_signedRhoBeta hr₀ hr hb
  exact intervalAbsLower_le_abs (by linarith [hg.1, hp.2])
    (by linarith [hg.2, hp.1])

/-- A proved cubic-loss floor from cell geometry alone. This is zero if the
outward defect interval contains zero; a positive floor is never assumed. -/
theorem StandardizedLaw.signedCellDefect_sq_div_four_le_loss
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {r₀ r₁ b₀ b₁ g₀ g₁ : ℝ}
    (hr₀ : 0 ≤ r₀) (hr : thirdAbsoluteMoment P ∈ Icc r₀ r₁)
    (hb : signedSecondMoment P ∈ Icc b₀ b₁)
    (hg : thirdSignedMoment P ∈ Icc g₀ g₁) :
    signedCellDefectLower r₀ r₁ b₀ b₁ g₀ g₁ ^ 2 / 4 ≤
      cubicLossMax (halfAbsMean P) (thirdAbsoluteMoment P)
        (signedSecondMoment P) (thirdSignedMoment P) := by
  have hd := signedCellDefectLower_le_abs hr₀ hr hb hg
  have hd0 : 0 ≤ signedCellDefectLower r₀ r₁ b₀ b₁ g₀ g₁ :=
    intervalAbsLower_nonneg _ _
  have hs : signedCellDefectLower r₀ r₁ b₀ b₁ g₀ g₁ ^ 2 ≤
      (thirdSignedMoment P-thirdAbsoluteMoment P*signedSecondMoment P)^2 := by
    nlinarith only [hd, hd0,
      sq_abs (thirdSignedMoment P-thirdAbsoluteMoment P*signedSecondMoment P)]
  exact (div_le_div_of_nonneg_right hs (by norm_num)).trans
    hP.defect_sq_div_four_le_cubicLossMax

/-- Uniform signed-box cap. Every parameter is an endpoint or a Fourier
budget; the loss floor is computed from the same box. -/
def signedMomentBoxCap (R r₀ r₁ b₀ b₁ g₀ g₁ KF sF c₀ c₁ : ℝ) : ℝ :=
  signedRemainderCellCap
    (jointRemainderCellA r₀ r₁ b₁ g₀ (jointProductUpper b₀ b₁ g₀ g₁)
      (signedCellDefectLower r₀ r₁ b₀ b₁ g₀ g₁ ^ 2 / 4))
    g₀ (1+((R+1)^2/(R+1/2))*(r₁-1))
    (-3*signedRhoBetaUpper r₀ r₁ b₁-k1CancellationRadius r₁)
    (-3*signedRhoBetaLower r₀ r₁ b₀+k1CancellationRadius r₁)
    KF sF c₀ c₁ r₀ r₁

/-- Assemble a cap for the actual remainder. Fifth integrability, the joint
constant, signed K1 enclosure, M4 cap and loss floor are all derived internally.
Only the listed support, cell, curvature and Fourier inputs remain. -/
theorem StandardizedLaw.conservationRemainder_le_signedMomentBox
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (H c : ℝ) {R r₀ r₁ b₀ b₁ g₀ g₁ KF sF c₀ c₁ : ℝ}
    (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R) (hR6 : R ≤ 6)
    (hr₀ : 0 ≤ r₀) (hr : thirdAbsoluteMoment P ∈ Icc r₀ r₁) (hu : r₁ ≤ 37/20)
    (hb : signedSecondMoment P ∈ Icc b₀ b₁)
    (hg : thirdSignedMoment P ∈ Icc g₀ g₁)
    (hc₀ : 0 < c₀) (hc : c ∈ Icc c₀ c₁)
    (hQ : 0 < signedCellCurvature g₀ c₀ r₀)
    (hE : |fourierRemainderE P n H| ≤ KF+sF*|H|) :
    conservationRemainder P n H c ≤
      signedMomentBoxCap R r₀ r₁ b₀ b₁ g₀ g₁ KF sF c₀ c₁ := by
  have hR0 : 0 ≤ R := by
    obtain ⟨x, hx⟩ := hR.exists
    exact (abs_nonneg x).trans hx
  have hcoef : 0 ≤ (R+1)^2/(R+1/2) := by positivity
  have hM : fourthMoment P ≤ 1+((R+1)^2/(R+1/2))*(r₁-1) :=
    (hP.fourthMoment_le_radial hR).trans
      (by nlinarith [mul_le_mul_of_nonneg_left hr.2 hcoef])
  have hRactual : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ 6 := hR.mono fun _ hx => hx.trans hR6
  have hk := hP.k1Moment_mem_Icc_of_signed_cell hRactual hr₀ hr.1 hr.2 hu hb.1 hb.2
  have hA := hP.conservation_constantTerm_le_jointBoxA hR hR6 hr₀ hr.1 hr.2
    hb.1 hb.2 hg.1 hg.2 (hP.signedCellDefect_sq_div_four_le_loss hr₀ hr hb hg)
  exact hP.conservationRemainder_le_signedCell n H c (integrable_fourth_of_ae_abs_le hR)
    hA hM hk.1 hk.2 hg.1 hc₀ hc.1 hc.2 hr₀ hr.1 hr.2 hQ hE

/-- Actual LOW and HIGH estimates discharge the Fourier budget in the box.
The LOW constants must be one simultaneously valid triple. -/
theorem StandardizedLaw.conservationRemainder_le_signedMomentBox_of_low_high
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (H c : ℝ) {R r₀ r₁ b₀ b₁ g₀ g₁ c₀ c₁ N : ℝ}
    (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R) (hR6 : R ≤ 6)
    (hr₀ : 0 ≤ r₀) (hr : thirdAbsoluteMoment P ∈ Icc r₀ r₁) (hu : r₁ ≤ 37/20)
    (hb : signedSecondMoment P ∈ Icc b₀ b₁)
    (hg : thirdSignedMoment P ∈ Icc g₀ g₁)
    (hc₀ : 0 < c₀) (hc : c ∈ Icc c₀ c₁)
    (hQ : 0 < signedCellCurvature g₀ c₀ r₀)
    (hN : 0 < N) (hNn : N ≤ (n : ℝ)) {L₀ L_H L₂ K_H : ℝ}
    (hL₀ : 0 ≤ L₀) (hKH : 0 ≤ K_H) (hL₂ : 0 ≤ L₂) (hLH : 0 ≤ L_H)
    (hlow : fourierLowIntegral P n H ≤
      (L₀ + L_H * |H|) / Real.sqrt (n : ℝ) + L₂ / (n : ℝ))
    (hhigh : Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ K_H) :
    conservationRemainder P n H c ≤ signedMomentBoxCap R r₀ r₁ b₀ b₁ g₀ g₁
      ((212/333)*(L₀+K_H+L₂/Real.sqrt N)) ((212/333)*L_H) c₀ c₁ :=
  hP.conservationRemainder_le_signedMomentBox n H c hR hR6 hr₀ hr hu hb hg hc₀ hc hQ
    (hP.abs_fourierRemainderE_le_floor_212_333 hN hNn H hL₀ hKH hL₂ hLH hlow hhigh)

end BerryEsseen
