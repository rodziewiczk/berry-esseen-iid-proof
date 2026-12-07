module

public import BerryEsseen.Probability.ConditionalVarianceFeasibility
public import BerryEsseen.Probability.SupportGapDefect

/-!
# Paying for inward conditional support with the defect

On a gap (-A,B), the outer third moments control 2B R₊ and 2A R₋.
The excess second moments add to R₊+R₋ = 1-m(A+B). If d is the
distance between the conditional means and θ the within-sign variance,
then md=1-θ. Thus the defect pays simultaneously for θ and for the
missing relative width 1-(A+B)/d. No bounded-support assumption is needed.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace BerryEsseen

/-- The defect pays for both the within-sign variance and the inward
support widths at any common lower bound for the two gap endpoints. -/
theorem StandardizedLaw.central_gap_variance_inward_price {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (g : BoundedSupportGap P) (hgL : g.left < 0) (hgR : 0 < g.right)
    {r : ℝ} (hr0 : 0 ≤ r) (hrA : r ≤ -g.left) (hrB : r ≤ g.right) :
    4*r*(totalCondVariance P+(1-totalCondVariance P)*
      (1-(g.right-g.left)/Mixture.signGap P)) ≤ supportGapDefect P := by
  let A := -g.left
  let B := g.right
  have hgap : ∀ᵐ x ∂(P : Measure ℝ), x ≤ -A ∨ B ≤ x :=
    measure_Ioo_eq_zero_iff_ae_le_or_ge.mp (by simpa [A,B] using g.measure_gap)
  obtain ⟨hRp,hRn,_,_,hTp,hTn,_⟩ :=
    hP.central_gap_moment_bounds (hr0.trans hrA) (hr0.trans hrB) hgap
  have hprice := (hP.central_support_gap_defect_bounds g hgL hgR).1
  change centralTPos P B+centralTNeg P A ≤ supportGapDefect P/2 at hprice
  have hp := mul_le_mul_of_nonneg_right hrB hRp
  have hn := mul_le_mul_of_nonneg_right hrA hRn
  have htotal : 4*r*(centralRPos P B+centralRNeg P A) ≤ supportGapDefect P := by
    linarith only [hprice,hp,hn,hTp,hTn]
  have hR : centralRPos P B+centralRNeg P A = 1-halfAbsMean P*(g.right-g.left) := by
    unfold centralRPos centralRNeg B A
    linarith only [posSecondMoment_add_negSecondMoment hP]
  have hmd : 1-totalCondVariance P = halfAbsMean P*Mixture.signGap P := by
    rw [hP.one_sub_totalCondVariance_eq,hP.halfAbsMean_eq_signGap_mul_prob]
    ring
  have heq : totalCondVariance P+(1-totalCondVariance P)*(1-(g.right-g.left)/Mixture.signGap P) =
      1-halfAbsMean P*(g.right-g.left) := by
    have hθ : totalCondVariance P = 1-halfAbsMean P*Mixture.signGap P := by linarith only [hmd]
    rw [hmd,hθ]
    field_simp [ne_of_gt (Mixture.signGap_pos hP)]
    ring
  rwa [heq,← hR]

/-- In particular the full inward width itself has an O(defect) price
after a positive endpoint clearance and between-sign variance are available. -/
theorem StandardizedLaw.central_gap_inward_price {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (g : BoundedSupportGap P) (hgL : g.left < 0) (hgR : 0 < g.right)
    {r : ℝ} (hr0 : 0 ≤ r) (hrA : r ≤ -g.left) (hrB : r ≤ g.right) :
    4*r*(1-totalCondVariance P)*(1-(g.right-g.left)/Mixture.signGap P) ≤ supportGapDefect P := by
  have hjoint := hP.central_gap_variance_inward_price g hgL hgR hr0 hrA hrB
  have hnonneg := mul_nonneg hr0 (totalCondVariance_nonneg P)
  linarith only [hjoint,hnonneg]

/-- The joint estimate also pays for the entire inward fraction without
dividing by the between-sign variance. The difference is θ times the
positive relative gap width. -/
theorem StandardizedLaw.central_gap_inward_fraction_price {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (g : BoundedSupportGap P) (hgL : g.left < 0) (hgR : 0 < g.right)
    {r : ℝ} (hr0 : 0 ≤ r) (hrA : r ≤ -g.left) (hrB : r ≤ g.right) :
    4*r*(1-(g.right-g.left)/Mixture.signGap P) ≤ supportGapDefect P := by
  have hjoint := hP.central_gap_variance_inward_price g hgL hgR hr0 hrA hrB
  have hwidth := div_nonneg (sub_nonneg.mpr g.left_lt_right.le) (Mixture.signGap_pos hP).le
  have hexcess := mul_nonneg (mul_nonneg hr0 (totalCondVariance_nonneg P)) hwidth
  linarith only [hjoint,hexcess]

end BerryEsseen
