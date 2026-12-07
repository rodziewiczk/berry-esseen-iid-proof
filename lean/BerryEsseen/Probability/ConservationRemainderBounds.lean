module

public import BerryEsseen.Probability.ConservationPhasePrice
public import BerryEsseen.Analysis.PairedCancellationNorm

/-!
# Upper bounds for the actual conservation remainder

Each incoming bound concerns the same P,n,H. These interfaces connect
moment and Fourier enclosures to conservation; numerical enclosures and
coverage of the optimizer's parameter domain remain obligations.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

/-- A direct envelope for R_c. The curvature estimate is a lower bound
because its coefficient in R_c is -H². No sign license is used. -/
theorem conservationRemainder_le_envelope
    (P : ProbabilityMeasure ℝ) (n : ℕ) (H c A B Q KF sF : ℝ)
    (hc : 0 ≤ c)
    (hA : 3 * signedSecondMoment P * supportGapJ P / 2 +
      3 * thirdAbsoluteMoment P * supportGapJ1 P - 3 * supportGapJ2 P -
        kqMoment P ≤ A)
    (hB : |c * k1Moment P +
      gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) * supportGapOmega P| ≤ B)
    (hQ : Q ≤ c * thirdAbsoluteMoment P +
      thirdSignedMoment P * gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) / 2)
    (hE : |fourierRemainderE P n H| ≤ KF + sF * |H|) :
    conservationRemainder P n H c ≤
      KF + c * A + (B + sF) * |H| - Q * H^2 := by
  have hconst := mul_le_mul_of_nonneg_left hA hc
  have hlinear : H * (c * k1Moment P +
      gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) * supportGapOmega P) ≤ |H| * B := by
    calc
      _ ≤ |H * (c * k1Moment P +
        gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) * supportGapOmega P)| :=
          le_abs_self _
      _ = |H| * |c * k1Moment P +
        gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) * supportGapOmega P| := abs_mul _ _
      _ ≤ |H| * B := mul_le_mul_of_nonneg_left hB (abs_nonneg H)
  have hquad := mul_le_mul_of_nonneg_left hQ (sq_nonneg H)
  have herror := (le_abs_self (fourierRemainderE P n H)).trans hE
  dsimp only [conservationRemainder]
  nlinarith


/-- The square-completed value at one parameter corner. -/
def remainderCornerCap (A B : ℝ → ℝ) (Q : ℝ → ℝ → ℝ)
    (KF sF c r : ℝ) : ℝ :=
  KF + c * A r + (B c + sF)^2 / (4 * Q c r)

/-- All four corners are retained, including singleton parameter intervals. -/
def remainderFourCornerCap (A B : ℝ → ℝ) (Q : ℝ → ℝ → ℝ)
    (KF sF c₀ c₁ r₀ r₁ : ℝ) : ℝ :=
  max (max (remainderCornerCap A B Q KF sF c₀ r₀)
    (remainderCornerCap A B Q KF sF c₀ r₁))
    (max (remainderCornerCap A B Q KF sF c₁ r₀)
      (remainderCornerCap A B Q KF sF c₁ r₁))

/-- Transfer four separately verified strict caps to their complete maximum. -/
theorem remainderFourCornerCap_lt {A B : ℝ → ℝ} {Q : ℝ → ℝ → ℝ}
    {KF sF c₀ c₁ r₀ r₁ T : ℝ}
    (h00 : remainderCornerCap A B Q KF sF c₀ r₀ < T)
    (h01 : remainderCornerCap A B Q KF sF c₀ r₁ < T)
    (h10 : remainderCornerCap A B Q KF sF c₁ r₀ < T)
    (h11 : remainderCornerCap A B Q KF sF c₁ r₁ < T) :
    remainderFourCornerCap A B Q KF sF c₀ c₁ r₀ r₁ < T :=
  max_lt (max_lt h00 h01) (max_lt h10 h11)

/-- Four-corner upper bound for the actual remainder. None of the moment,
Fourier or parameter-cell hypotheses is acquired by this theorem itself. -/
theorem conservationRemainder_le_fourCorner
    (P : ProbabilityMeasure ℝ) (n : ℕ) (H c : ℝ)
    {A B : ℝ → ℝ} {Q : ℝ → ℝ → ℝ} {KF sF c₀ c₁ r₀ r₁ : ℝ}
    (hc₀_pos : 0 < c₀) (hc₀ : c₀ ≤ c) (hc₁ : c ≤ c₁)
    (hr₀ : r₀ ≤ thirdAbsoluteMoment P) (hr₁ : thirdAbsoluteMoment P ≤ r₁)
    (hA : 3 * signedSecondMoment P * supportGapJ P / 2 +
      3 * thirdAbsoluteMoment P * supportGapJ1 P - 3 * supportGapJ2 P -
        kqMoment P ≤ A (thirdAbsoluteMoment P))
    (hB : |c * k1Moment P +
      gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) * supportGapOmega P| ≤ B c)
    (hQ : Q c (thirdAbsoluteMoment P) ≤ c * thirdAbsoluteMoment P +
      thirdSignedMoment P * gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) / 2)
    (hE : |fourierRemainderE P n H| ≤ KF + sF * |H|)
    (hA_conv : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      A ((1-t)*r₀+t*r₁) ≤ (1-t)*A r₀+t*A r₁)
    (hB_conv : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      B ((1-t)*c₀+t*c₁) ≤ (1-t)*B c₀+t*B c₁)
    (hQ_aff : ∀ r t : ℝ, Q ((1-t)*c₀+t*c₁) r = (1-t)*Q c₀ r+t*Q c₁ r)
    (hQ_conc : ∀ c t : ℝ, 0 ≤ t → t ≤ 1 →
      (1-t)*Q c r₀+t*Q c r₁ ≤ Q c ((1-t)*r₀+t*r₁))
    (hQ00 : 0 < Q c₀ r₀) (hQ01 : 0 < Q c₀ r₁)
    (hQ10 : 0 < Q c₁ r₀) (hQ11 : 0 < Q c₁ r₁) :
    conservationRemainder P n H c ≤
      remainderFourCornerCap A B Q KF sF c₀ c₁ r₀ r₁ := by
  have henv := conservationRemainder_le_envelope P n H c
    (A (thirdAbsoluteMoment P)) (B c) (Q c (thirdAbsoluteMoment P)) KF sF
    (hc₀_pos.le.trans hc₀) hA hB hQ hE
  have hcorn := fourCorner_feedback_before_square_completion
    (K_F := KF) (s_F := sF) (H := H) hc₀_pos hc₀ hc₁ hr₀ hr₁
    hA_conv hB_conv hQ_aff hQ_conc hQ00 hQ01 hQ10 hQ11
  exact henv.trans (hcorn.1.trans hcorn.2)

end BerryEsseen
