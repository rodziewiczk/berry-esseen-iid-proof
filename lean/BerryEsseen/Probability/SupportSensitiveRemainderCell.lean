module

public import BerryEsseen.Probability.SignedMomentCell
public import BerryEsseen.Probability.SupportSensitiveK1

/-!
# Remainder cells using the actual support radius in K1

The support and signed moment box concern one standardized law. Radial pricing
now retains R in the K1 cancellation radius as well as in M4. The joint constant
and curvature are the previously proved signed bounds. The explicit range
41/20 <= R <= 6 licenses all these ingredients. Neither the numerical support
input nor a Fourier budget nor a cover of all optimizer cells is acquired here.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

/-- Uniform signed-box cap with support-sensitive K1 cancellation. Every
parameter is an endpoint or a Fourier budget; the loss floor is derived. -/
def supportSensitiveMomentBoxCap (R r₀ r₁ b₀ b₁ g₀ g₁ KF sF c₀ c₁ : ℝ) : ℝ :=
  signedRemainderCellCap
    (jointRemainderCellA r₀ r₁ b₁ g₀ (jointProductUpper b₀ b₁ g₀ g₁)
      (signedCellDefectLower r₀ r₁ b₀ b₁ g₀ g₁ ^ 2 / 4))
    g₀ (1+((R+1)^2/(R+1/2))*(r₁-1))
    (-3*signedRhoBetaUpper r₀ r₁ b₁-supportK1Radius R r₁)
    (-3*signedRhoBetaLower r₀ r₁ b₀+supportK1Radius R r₁)
    KF sF c₀ c₁ r₀ r₁

/-- Assemble a cap for the actual remainder. Fourth integrability, the joint
constant, signed K1 enclosure, M4 cap and loss floor are all derived internally.
Only the listed support, cell, curvature and Fourier inputs remain. -/
theorem StandardizedLaw.conservationRemainder_le_supportSensitiveMomentBox
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (H c : ℝ) {R r₀ r₁ b₀ b₁ g₀ g₁ KF sF c₀ c₁ : ℝ}
    (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    (hRlo : 41/20 ≤ R) (hR6 : R ≤ 6)
    (hr₀ : 0 ≤ r₀) (hr : thirdAbsoluteMoment P ∈ Icc r₀ r₁) (hu : r₁ ≤ 37/20)
    (hb : signedSecondMoment P ∈ Icc b₀ b₁)
    (hg : thirdSignedMoment P ∈ Icc g₀ g₁)
    (hc₀ : 0 < c₀) (hc : c ∈ Icc c₀ c₁)
    (hQ : 0 < signedCellCurvature g₀ c₀ r₀)
    (hE : |fourierRemainderE P n H| ≤ KF+sF*|H|) :
    conservationRemainder P n H c ≤
      supportSensitiveMomentBoxCap R r₀ r₁ b₀ b₁ g₀ g₁ KF sF c₀ c₁ := by
  have hR0 : 0 ≤ R := by
    obtain ⟨x, hx⟩ := hR.exists
    exact (abs_nonneg x).trans hx
  have hcoef : 0 ≤ (R+1)^2/(R+1/2) := by positivity
  have hM : fourthMoment P ≤ 1+((R+1)^2/(R+1/2))*(r₁-1) :=
    (hP.fourthMoment_le_radial hR).trans
      (by nlinarith [mul_le_mul_of_nonneg_left hr.2 hcoef])
  have hk := hP.k1Moment_mem_Icc_of_support_signed_cell hR hRlo hr₀ hr.1 hr.2 hu hb.1 hb.2
  have hA := hP.conservation_constantTerm_le_jointBoxA hR hR6 hr₀ hr.1 hr.2
    hb.1 hb.2 hg.1 hg.2 (hP.signedCellDefect_sq_div_four_le_loss hr₀ hr hb hg)
  exact hP.conservationRemainder_le_signedCell n H c (integrable_fourth_of_ae_abs_le hR)
    hA hM hk.1 hk.2 hg.1 hc₀ hc.1 hc.2 hr₀ hr.1 hr.2 hQ hE

/-- Actual LOW and HIGH estimates discharge the Fourier budget in the box.
The LOW constants must be one simultaneously valid triple. -/
theorem StandardizedLaw.conservationRemainder_le_supportSensitiveMomentBox_of_low_high
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (H c : ℝ) {R r₀ r₁ b₀ b₁ g₀ g₁ c₀ c₁ N : ℝ}
    (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    (hRlo : 41/20 ≤ R) (hR6 : R ≤ 6)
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
    conservationRemainder P n H c ≤ supportSensitiveMomentBoxCap R r₀ r₁ b₀ b₁ g₀ g₁
      ((212/333)*(L₀+K_H+L₂/Real.sqrt N)) ((212/333)*L_H) c₀ c₁ :=
  hP.conservationRemainder_le_supportSensitiveMomentBox n H c hR hRlo hR6 hr₀ hr hu hb hg hc₀ hc hQ
    (hP.abs_fourierRemainderE_le_floor_212_333 hN hNn H hL₀ hKH hL₂ hLH hlow hhigh)

end BerryEsseen
