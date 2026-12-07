module

public import BerryEsseen.Probability.ConservationRemainderBounds
public import BerryEsseen.Probability.UnlicensedRemainderBounds
public import BerryEsseen.Analysis.FourCornerEnvelope
public import BerryEsseen.Analysis.FourierActualRemainder

/-!
# First-pass conservation cells without a central-gap assumption

Support, moment and Fourier bounds remain explicit inputs. The polynomial
constant term, linear-term enclosure, curvature, convexity and positive
corner divisors are derived for the same law. No small defect or positive
phase-density lower bound is used to obtain the initial envelope.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

/-- The full four-corner cap with phase density initially enclosed in [0,2/5]. -/
def unlicensedCellCap (b gammaLower M k_l k_u KF sF c₀ c₁ r₀ r₁ : ℝ) : ℝ :=
  remainderFourCornerCap (unlicensedRemainderA b gammaLower)
    (fourCornerB k_l k_u (-1/2) (2*M/3-1/2) 0)
    (fun c r => (c-1/5)*r) KF sF c₀ c₁ r₀ r₁

/-- The linear term is controlled by actual K1 and fourth-moment intervals;
no sign of gamma, positive phase floor, or central gap is required. -/
theorem StandardizedLaw.conservation_linearTerm_le_fourCornerB
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (H c : ℝ) {M k_l k_u : ℝ}
    (h4 : Integrable (fun x : ℝ => x^4) (P : Measure ℝ))
    (hM : fourthMoment P ≤ M) (hc : 0 ≤ c)
    (hkl : k_l ≤ k1Moment P) (hku : k1Moment P ≤ k_u) :
    |c*k1Moment P + gaussianPDFReal 0 1 (H/Real.sqrt (n : ℝ))*supportGapOmega P| ≤
      fourCornerB k_l k_u (-1/2) (2*M/3-1/2) 0 c := by
  obtain ⟨hu₀, hu₁⟩ := hP.supportGapOmega_bounds h4 hM
  exact abs_linear_term_le_fourCornerB hc (by norm_num) hkl hku (by linarith) hu₁
    (gaussianPDFReal_nonneg 0 1 _)
    (((gaussianPDFReal_bounds_of_abs_le (le_refl |H/Real.sqrt (n : ℝ)|)).2).trans
      certConstPhi0_upper.le)

/-- An upper bound for the actual remainder throughout an input parameter cell.
The moment/support/Fourier input enclosures have not been acquired here. -/
theorem StandardizedLaw.conservationRemainder_le_unlicensedCell
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (H c : ℝ) {R b gammaLower M k_l k_u KF sF c₀ c₁ r₀ r₁ : ℝ}
    (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R) (hR6 : R ≤ 6)
    (hb : |signedSecondMoment P| ≤ b) (hgamma : gammaLower ≤ thirdSignedMoment P)
    (hM : fourthMoment P ≤ M) (hkl : k_l ≤ k1Moment P) (hku : k1Moment P ≤ k_u)
    (hc₀ : 1 / 5 < c₀) (hc : c₀ ≤ c) (hc₁ : c ≤ c₁)
    (hr₀ : 0 < r₀) (hr : r₀ ≤ thirdAbsoluteMoment P) (hr₁ : thirdAbsoluteMoment P ≤ r₁)
    (hE : |fourierRemainderE P n H| ≤ KF + sF * |H|) :
    conservationRemainder P n H c ≤
      unlicensedCellCap b gammaLower M k_l k_u KF sF c₀ c₁ r₀ r₁ := by
  have hcpos : 0 < c₀ := by linarith
  have hc1 : 1/5 < c₁ := hc₀.trans_le (hc.trans hc₁)
  have hr1 : 0 < r₁ := hr₀.trans_le (hr.trans hr₁)
  exact conservationRemainder_le_fourCorner P n H c hcpos hc hc₁ hr hr₁
    (hP.conservation_constantTerm_le_unlicensedA hR hR6 hb hgamma)
    (hP.conservation_linearTerm_le_fourCornerB n H c
      (integrable_fourth_of_ae_abs_le hR) hM (hcpos.le.trans hc) hkl hku)
    (hP.conservation_curvature_lower n H c) hE
    (fun t ht₀ ht₁ => unlicensedRemainderA_seg_le b gammaLower hr₀.le hr1.le ht₀ ht₁)
    (fun t ht₀ ht₁ => fourCornerB_seg_le ht₀ ht₁)
    (fun r t => by ring)
    (fun c t _ _ => by nlinarith only [])
    (mul_pos (sub_pos.mpr hc₀) hr₀) (mul_pos (sub_pos.mpr hc₀) hr1)
    (mul_pos (sub_pos.mpr hc1) hr₀) (mul_pos (sub_pos.mpr hc1) hr1)

/-- The coarse K1 interval is derived internally from support and the upper
rho endpoint. It retains rho<=37/20, the exact range of that K1 estimate. -/
theorem StandardizedLaw.conservationRemainder_le_symmetric_unlicensedCell
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (H c : ℝ) {R b gammaLower M KF sF c₀ c₁ r₀ r₁ : ℝ}
    (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R) (hR6 : R ≤ 6)
    (hb : |signedSecondMoment P| ≤ b) (hgamma : gammaLower ≤ thirdSignedMoment P)
    (hM : fourthMoment P ≤ M)
    (hc₀ : 1 / 5 < c₀) (hc : c₀ ≤ c) (hc₁ : c ≤ c₁)
    (hr₀ : 0 < r₀) (hr : r₀ ≤ thirdAbsoluteMoment P) (hr₁ : thirdAbsoluteMoment P ≤ r₁)
    (hu : r₁ ≤ 37/20) (hE : |fourierRemainderE P n H| ≤ KF+sF*|H|) :
    conservationRemainder P n H c ≤ unlicensedCellCap b gammaLower M
      (-unlicensedK1Cap b r₁) (unlicensedK1Cap b r₁) KF sF c₀ c₁ r₀ r₁ := by
  obtain ⟨hkl, hku⟩ := hP.k1Moment_mem_Icc_of_rho_le hR hR6 hb hr₁ hu
  exact hP.conservationRemainder_le_unlicensedCell n H c hR hR6 hb hgamma
    hM hkl hku hc₀ hc hc₁ hr₀ hr hr₁ hE

/-- The actual LOW/HIGH integral bounds supply the Fourier input of the cell.
A complete LOW triple is retained; its coordinates must not be mixed between
incompatible estimates. -/
theorem StandardizedLaw.conservationRemainder_le_unlicensedCell_of_low_high
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (H c : ℝ) {N R b gammaLower M k_l k_u c₀ c₁ r₀ r₁ : ℝ}
    (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R) (hR6 : R ≤ 6)
    (hb : |signedSecondMoment P| ≤ b) (hgamma : gammaLower ≤ thirdSignedMoment P)
    (hM : fourthMoment P ≤ M) (hkl : k_l ≤ k1Moment P) (hku : k1Moment P ≤ k_u)
    (hc₀ : 1 / 5 < c₀) (hc : c₀ ≤ c) (hc₁ : c ≤ c₁)
    (hr₀ : 0 < r₀) (hr : r₀ ≤ thirdAbsoluteMoment P) (hr₁ : thirdAbsoluteMoment P ≤ r₁)
    (hN : 0 < N) (hNn : N ≤ (n : ℝ)) {L₀ L_H L₂ K_H : ℝ}
    (hL₀ : 0 ≤ L₀) (hKH : 0 ≤ K_H) (hL₂ : 0 ≤ L₂) (hLH : 0 ≤ L_H)
    (hlow : fourierLowIntegral P n H ≤
      (L₀ + L_H * |H|) / Real.sqrt (n : ℝ) + L₂ / (n : ℝ))
    (hhigh : Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ K_H) :
    conservationRemainder P n H c ≤ unlicensedCellCap b gammaLower M k_l k_u
      ((212/333)*(L₀+K_H+L₂/Real.sqrt N)) ((212/333)*L_H) c₀ c₁ r₀ r₁ :=
  hP.conservationRemainder_le_unlicensedCell n H c hR hR6 hb hgamma hM hkl hku
    hc₀ hc hc₁ hr₀ hr hr₁
    (hP.abs_fourierRemainderE_le_floor_212_333 hN hNn H hL₀ hKH hL₂ hLH hlow hhigh)

end BerryEsseen
