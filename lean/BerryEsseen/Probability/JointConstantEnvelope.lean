module

public import BerryEsseen.Probability.UnlicensedRemainderBounds
public import BerryEsseen.Analysis.HankelAndCubicLoss

/-!
# A signed, joint envelope for the constant conservation term

The three cubic losses are alternative bounds for one moment expression, so
their maximum is available, not their sum. The actual half absolute mean is
retained in the third loss. The signed beta-gamma product is also retained.

The box bound below deliberately freezes a uniform constant on a cell. It
does not assert convexity of the joint expression or acquire any positive
loss: every loss floor remains an explicit hypothesis.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory

namespace BerryEsseen

/-- The strongest of three proved, alternative cubic-moment losses. -/
def cubicLossMax (m rho beta gamma : ℝ) : ℝ :=
  max (cubicLoss1 rho beta gamma)
    (max (cubicLoss2 rho beta gamma) (cubicLoss3 m rho beta gamma))

/-- The third loss supplies a simple square floor when `0 < m ≤ 1/2`.
This uses the maximum once; it does not add the alternative losses. -/
theorem defect_sq_div_four_le_cubicLossMax {m rho beta gamma : ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1 / 2) :
    (gamma - rho * beta) ^ 2 / 4 ≤ cubicLossMax m rho beta gamma := by
  have h3 : (gamma - rho * beta) ^ 2 / 4 ≤ cubicLoss3 m rho beta gamma := by
    unfold cubicLoss3
    apply (le_div_iff₀ (show 0 < 8 * m by positivity)).2
    have h := mul_le_mul_of_nonneg_left hm1 (sq_nonneg (gamma - rho * beta))
    linarith only [h]
  exact h3.trans ((le_max_right _ _).trans (le_max_right _ _))

/-- A proved actual-law loss floor. Any positive numerical floor still
requires a lower bound on the actual signed moment defect. -/
theorem StandardizedLaw.defect_sq_div_four_le_cubicLossMax
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    (thirdSignedMoment P - thirdAbsoluteMoment P * signedSecondMoment P) ^ 2 / 4 ≤
      cubicLossMax (halfAbsMean P) (thirdAbsoluteMoment P)
        (signedSecondMoment P) (thirdSignedMoment P) :=
  BerryEsseen.defect_sq_div_four_le_cubicLossMax hP.halfAbsMean_pos
    hP.four_mul_halfAbsMean_sq_le.2

/-- Zero loss is always valid and makes no defect-acquisition claim. -/
theorem StandardizedLaw.cubicLossMax_nonneg {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    0 ≤ cubicLossMax (halfAbsMean P) (thirdAbsoluteMoment P)
      (signedSecondMoment P) (thirdSignedMoment P) :=
  (div_nonneg (sq_nonneg _) (by norm_num)).trans hP.defect_sq_div_four_le_cubicLossMax

/-- A lower absolute-defect bound supplies a numerical square-loss floor.
The nonnegative distance can, for example, come from a signed cell interval. -/
theorem defectLower_sq_div_four_le_cubicLossMax {m rho beta gamma d : ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1 / 2) (hd0 : 0 ≤ d)
    (hd : d ≤ |gamma - rho * beta|) :
    d ^ 2 / 4 ≤ cubicLossMax m rho beta gamma := by
  have hsq : d ^ 2 ≤ (gamma - rho * beta) ^ 2 := by
    nlinarith only [hd0, hd, sq_abs (gamma - rho * beta)]
  exact (div_le_div_of_nonneg_right hsq (by norm_num)).trans
    (defect_sq_div_four_le_cubicLossMax hm0 hm1)

/-- Actual-law square-loss floor from any proved nonnegative lower bound
for the absolute signed moment defect. -/
theorem StandardizedLaw.defectLower_sq_div_four_le_cubicLossMax
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {d : ℝ}
    (hd0 : 0 ≤ d)
    (hd : d ≤ |thirdSignedMoment P - thirdAbsoluteMoment P * signedSecondMoment P|) :
    d ^ 2 / 4 ≤ cubicLossMax (halfAbsMean P) (thirdAbsoluteMoment P)
      (signedSecondMoment P) (thirdSignedMoment P) :=
  BerryEsseen.defectLower_sq_div_four_le_cubicLossMax hP.halfAbsMean_pos
    hP.four_mul_halfAbsMean_sq_le.2 hd0 hd

/-- The maximum-loss bound expressed using the actual Kq moment. -/
theorem StandardizedLaw.neg_kqMoment_le_max_cubicLoss
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (h5 : Integrable (fun x : ℝ => |x| ^ 5) (P : Measure ℝ)) :
    -kqMoment P ≤ thirdAbsoluteMoment P ^ 3 / 4 -
      cubicLossMax (halfAbsMean P) (thirdAbsoluteMoment P)
        (signedSecondMoment P) (thirdSignedMoment P) +
      3 * signedSecondMoment P * thirdSignedMoment P / 2 -
      thirdAbsoluteMoment P / 2 := by
  have h := hP.cubic_moment_gap_le_max_losses h5
  unfold kqMoment kqFromMoments cubicLossMax
  linarith

/-- Joint constant envelope before any central gap is licensed. For a
negative coefficient of J, its lower bound zero is the appropriate endpoint. -/
def jointRemainderA (m rho beta gamma : ℝ) : ℝ :=
  max 0 (3 * beta / 2 + 3 * rho ^ 2 / 8) * (rho + 1) +
    15 * (rho - gamma) / 4 + rho ^ 3 / 4 -
    cubicLossMax m rho beta gamma + 3 * beta * gamma / 2 - rho / 2

/-- The actual conservation constant term, using the same law in every
moment and gap charge. Bounded support supplies fifth-moment integrability. -/
theorem StandardizedLaw.conservation_constantTerm_le_jointA
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {R : ℝ}
    (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R) (hR6 : R ≤ 6) :
    3 * signedSecondMoment P * supportGapJ P / 2 +
      3 * thirdAbsoluteMoment P * supportGapJ1 P - 3 * supportGapJ2 P -
      kqMoment P ≤ jointRemainderA (halfAbsMean P) (thirdAbsoluteMoment P)
        (signedSecondMoment P) (thirdSignedMoment P) := by
  obtain ⟨hJ0, _, hJ⟩ := hP.supportGapJ_bounds
  have hgap := hP.supportGap_negative_charge_le_six hR hR6
  have hkq := hP.neg_kqMoment_le_max_cubicLoss
    (integrable_abs_pow_of_ae_abs_le hR 5)
  have hcoeffJ :
      (3 * signedSecondMoment P / 2 + 3 * thirdAbsoluteMoment P ^ 2 / 8) *
          supportGapJ P ≤
        max 0 (3 * signedSecondMoment P / 2 + 3 * thirdAbsoluteMoment P ^ 2 / 8) *
          (thirdAbsoluteMoment P + 1) :=
    mul_le_mul (le_max_right _ _) hJ hJ0 (le_max_left _ _)
  unfold jointRemainderA
  linarith only [hgap, hkq, hcoeffJ]

/-- Upper bound for a signed product on a closed rectangle. -/
def jointProductUpper (b0 b1 g0 g1 : ℝ) : ℝ :=
  max (max (b0 * g0) (b0 * g1)) (max (b1 * g0) (b1 * g1))

/-- All four vertices are needed when the signs of both factors vary.
This proof includes zero and singleton intervals. -/
theorem mul_le_jointProductUpper {beta gamma b0 b1 g0 g1 : ℝ}
    (hb0 : b0 ≤ beta) (hb1 : beta ≤ b1)
    (hg0 : g0 ≤ gamma) (hg1 : gamma ≤ g1) :
    beta * gamma ≤ jointProductUpper b0 b1 g0 g1 := by
  unfold jointProductUpper
  by_cases hg : 0 ≤ gamma
  · have h := mul_le_mul_of_nonneg_right hb1 hg
    by_cases hb : 0 ≤ b1
    · exact h.trans ((mul_le_mul_of_nonneg_left hg1 hb).trans
        ((le_max_right _ _).trans (le_max_right _ _)))
    · exact h.trans ((mul_le_mul_of_nonpos_left hg0 (le_of_not_ge hb)).trans
        ((le_max_left _ _).trans (le_max_right _ _)))
  · have h := mul_le_mul_of_nonpos_right hb0 (le_of_not_ge hg)
    by_cases hb : 0 ≤ b0
    · exact h.trans ((mul_le_mul_of_nonneg_left hg1 hb).trans
        ((le_max_right _ _).trans (le_max_left _ _)))
    · exact h.trans ((mul_le_mul_of_nonpos_left hg0 (le_of_not_ge hb)).trans
        ((le_max_left _ _).trans (le_max_left _ _)))

/-- A uniform scalar cap on a signed moment cell. The product ceiling can
come from a rectangle or a tighter, separately justified common-law bound. -/
def jointRemainderCellA (r0 r1 b1 g0 bgUpper lossLower : ℝ) : ℝ :=
  max 0 (3 * b1 / 2 + 3 * r1 ^ 2 / 8) * (r1 + 1) +
    15 * (r1 - g0) / 4 + r1 ^ 3 / 4 - lossLower +
    3 * bgUpper / 2 - r0 / 2

/-- Monotone endpoint bounds and an explicit loss floor yield a uniform
constant. No joint convexity, sign of beta/gamma, or positive loss is assumed. -/
theorem jointRemainderA_le_cell
    {m rho beta gamma r0 r1 b1 g0 bgUpper lossLower : ℝ}
    (hr0 : 0 ≤ r0) (hrlo : r0 ≤ rho) (hrhi : rho ≤ r1)
    (hb : beta ≤ b1) (hg : g0 ≤ gamma) (hbg : beta * gamma ≤ bgUpper)
    (hloss : lossLower ≤ cubicLossMax m rho beta gamma) :
    jointRemainderA m rho beta gamma ≤
      jointRemainderCellA r0 r1 b1 g0 bgUpper lossLower := by
  have hr : 0 ≤ rho := hr0.trans hrlo
  have h2 := pow_le_pow_left₀ hr hrhi 2
  have h3 := pow_le_pow_left₀ hr hrhi 3
  have hc : max 0 (3 * beta / 2 + 3 * rho ^ 2 / 8) ≤
      max 0 (3 * b1 / 2 + 3 * r1 ^ 2 / 8) :=
    max_le_max (le_refl _) (by linarith)
  have hprod := mul_le_mul hc (show rho + 1 ≤ r1 + 1 by linarith)
    (show 0 ≤ rho + 1 by linarith) (le_max_left 0 (3 * b1 / 2 + 3 * r1 ^ 2 / 8))
  unfold jointRemainderA jointRemainderCellA
  linarith only [hprod, h3, hg, hbg, hloss, hrlo, hrhi]

/-- Actual-law version allowing a product bound tighter than a rectangle. -/
theorem StandardizedLaw.conservation_constantTerm_le_jointCellA
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R r0 r1 b1 g0 bgUpper lossLower : ℝ}
    (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R) (hR6 : R ≤ 6)
    (hr0 : 0 ≤ r0) (hrlo : r0 ≤ thirdAbsoluteMoment P)
    (hrhi : thirdAbsoluteMoment P ≤ r1) (hb : signedSecondMoment P ≤ b1)
    (hg : g0 ≤ thirdSignedMoment P)
    (hbg : signedSecondMoment P * thirdSignedMoment P ≤ bgUpper)
    (hloss : lossLower ≤ cubicLossMax (halfAbsMean P) (thirdAbsoluteMoment P)
      (signedSecondMoment P) (thirdSignedMoment P)) :
    3 * signedSecondMoment P * supportGapJ P / 2 +
      3 * thirdAbsoluteMoment P * supportGapJ1 P - 3 * supportGapJ2 P -
      kqMoment P ≤ jointRemainderCellA r0 r1 b1 g0 bgUpper lossLower :=
  (hP.conservation_constantTerm_le_jointA hR hR6).trans
    (jointRemainderA_le_cell hr0 hrlo hrhi hb hg hbg hloss)

/-- A closed signed moment box supplies its own four-vertex product cap.
The loss floor is still explicit; it must be justified on the actual law. -/
theorem StandardizedLaw.conservation_constantTerm_le_jointBoxA
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R r0 r1 b0 b1 g0 g1 lossLower : ℝ}
    (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R) (hR6 : R ≤ 6)
    (hr0 : 0 ≤ r0) (hrlo : r0 ≤ thirdAbsoluteMoment P)
    (hrhi : thirdAbsoluteMoment P ≤ r1)
    (hb0 : b0 ≤ signedSecondMoment P) (hb1 : signedSecondMoment P ≤ b1)
    (hg0 : g0 ≤ thirdSignedMoment P) (hg1 : thirdSignedMoment P ≤ g1)
    (hloss : lossLower ≤ cubicLossMax (halfAbsMean P) (thirdAbsoluteMoment P)
      (signedSecondMoment P) (thirdSignedMoment P)) :
    3 * signedSecondMoment P * supportGapJ P / 2 +
      3 * thirdAbsoluteMoment P * supportGapJ1 P - 3 * supportGapJ2 P -
      kqMoment P ≤
        jointRemainderCellA r0 r1 b1 g0 (jointProductUpper b0 b1 g0 g1) lossLower :=
  hP.conservation_constantTerm_le_jointCellA hR hR6 hr0 hrlo hrhi hb1 hg0
    (mul_le_jointProductUpper hb0 hb1 hg0 hg1) hloss

end BerryEsseen
