module

public import BerryEsseen.Probability.UnlicensedRemainderCell
public import BerryEsseen.Probability.SignedCurvature

/-!
# Four-corner remainder bounds with signed curvature

The constant-term ceiling is uniform on the input cell. The linear envelope
retains a signed K1 interval. The gamma lower bound improves the curvature;
one strictly positive lower-left corner licenses all four denominators.
No numerical coverage or small-defect hypothesis is supplied by this module.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

/-- Complete cap for a cell with a uniform constant term and signed gamma. -/
def signedRemainderCellCap
    (A gammaLower M k_l k_u KF sF c₀ c₁ r₀ r₁ : ℝ) : ℝ :=
  remainderFourCornerCap (fun _ => A)
    (fourCornerB k_l k_u (-1/2) (2*M/3-1/2) 0)
    (signedCellCurvature gammaLower) KF sF c₀ c₁ r₀ r₁

/-- Actual remainder bound before sign or gap licensing. The constant-term
and moment inputs must all concern this same law P. -/
theorem StandardizedLaw.conservationRemainder_le_signedCell
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (H c : ℝ) {A gammaLower M k_l k_u KF sF c₀ c₁ r₀ r₁ : ℝ}
    (h4 : Integrable (fun x : ℝ => x^4) (P : Measure ℝ))
    (hA : 3 * signedSecondMoment P * supportGapJ P / 2 +
      3 * thirdAbsoluteMoment P * supportGapJ1 P - 3 * supportGapJ2 P -
        kqMoment P ≤ A)
    (hM : fourthMoment P ≤ M) (hkl : k_l ≤ k1Moment P) (hku : k1Moment P ≤ k_u)
    (hg : gammaLower ≤ thirdSignedMoment P)
    (hc₀ : 0 < c₀) (hc : c₀ ≤ c) (hc₁ : c ≤ c₁)
    (hr₀ : 0 ≤ r₀) (hr : r₀ ≤ thirdAbsoluteMoment P) (hr₁ : thirdAbsoluteMoment P ≤ r₁)
    (hQ : 0 < signedCellCurvature gammaLower c₀ r₀)
    (hE : |fourierRemainderE P n H| ≤ KF + sF * |H|) :
    conservationRemainder P n H c ≤
      signedRemainderCellCap A gammaLower M k_l k_u KF sF c₀ c₁ r₀ r₁ := by
  have hcc : c₀ ≤ c₁ := hc.trans hc₁
  have hrr : r₀ ≤ r₁ := hr.trans hr₁
  exact conservationRemainder_le_fourCorner P n H c hc₀ hc hc₁ hr hr₁ hA
    (hP.conservation_linearTerm_le_fourCornerB n H c h4 hM
      (hc₀.le.trans hc) hkl hku)
    (conservation_curvature_lower_of_gamma_ge P n H c hg) hE
    (fun _ _ _ => by nlinarith only [])
    (fun _ ht₀ ht₁ => fourCornerB_seg_le ht₀ ht₁)
    (fun _ _ => by dsimp [signedCellCurvature]; ring)
    (fun _ _ _ _ => by dsimp [signedCellCurvature]; nlinarith only [])
    hQ
    (signedCellCurvature_pos_of_lower_corner hc₀.le le_rfl hr₀ hrr hQ)
    (signedCellCurvature_pos_of_lower_corner hc₀.le hcc hr₀ le_rfl hQ)
    (signedCellCurvature_pos_of_lower_corner hc₀.le hcc hr₀ hrr hQ)

/-- Use actual LOW/HIGH integral estimates to discharge the Fourier error
input of the signed cell, keeping one coherent LOW triple. -/
theorem StandardizedLaw.conservationRemainder_le_signedCell_of_low_high
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (H c : ℝ) {A gammaLower M k_l k_u c₀ c₁ r₀ r₁ N : ℝ}
    (h4 : Integrable (fun x : ℝ => x^4) (P : Measure ℝ))
    (hA : 3 * signedSecondMoment P * supportGapJ P / 2 +
      3 * thirdAbsoluteMoment P * supportGapJ1 P - 3 * supportGapJ2 P -
        kqMoment P ≤ A)
    (hM : fourthMoment P ≤ M) (hkl : k_l ≤ k1Moment P) (hku : k1Moment P ≤ k_u)
    (hg : gammaLower ≤ thirdSignedMoment P)
    (hc₀ : 0 < c₀) (hc : c₀ ≤ c) (hc₁ : c ≤ c₁)
    (hr₀ : 0 ≤ r₀) (hr : r₀ ≤ thirdAbsoluteMoment P) (hr₁ : thirdAbsoluteMoment P ≤ r₁)
    (hQ : 0 < signedCellCurvature gammaLower c₀ r₀)
    (hN : 0 < N) (hNn : N ≤ (n : ℝ)) {L₀ L_H L₂ K_H : ℝ}
    (hL₀ : 0 ≤ L₀) (hKH : 0 ≤ K_H) (hL₂ : 0 ≤ L₂) (hLH : 0 ≤ L_H)
    (hlow : fourierLowIntegral P n H ≤
      (L₀ + L_H * |H|) / Real.sqrt (n : ℝ) + L₂ / (n : ℝ))
    (hhigh : Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ K_H) :
    conservationRemainder P n H c ≤ signedRemainderCellCap A gammaLower M k_l k_u
      ((212/333)*(L₀+K_H+L₂/Real.sqrt N)) ((212/333)*L_H) c₀ c₁ r₀ r₁ :=
  hP.conservationRemainder_le_signedCell n H c h4 hA hM hkl hku hg
    hc₀ hc hc₁ hr₀ hr hr₁ hQ
    (hP.abs_fourierRemainderE_le_floor_212_333 hN hNn H hL₀ hKH hL₂ hLH hlow hhigh)

end BerryEsseen
