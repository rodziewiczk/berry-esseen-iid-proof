module

public import BerryEsseen.Probability.SupportSensitiveRemainderCell

/-!
# Signed conservation before acquisition of the central gap

The negative-gap charge integrates the kernel `x (R-x) (x-r)`.
The parabola `(R-x)(x-r)` has maximum `(R-r)^2/4`, hence the
normalized primitive costs at most `(R-r)^2/8`. Retaining this width
and the signs of the two moments gives a cell estimate on the first
support box, without requiring a gap at zero.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

/-- Width-based upper bound on the normalized negative-gap primitive. -/
theorem negGapPrimitive_div_sq_le_width {R r v : ℝ} (hr : 0 < r) (hv : r ≤ v) :
    max (negGapPrimitive R r v / v^2) 0 ≤ (R-r)^2/8 := by
  refine max_le ?_ (by positivity)
  apply (div_le_iff₀ (sq_pos_of_pos (hr.trans_le hv))).mpr
  let t := v-r
  let d := (r-R)/2
  have ht : 0 ≤ t := sub_nonneg.mpr hv
  -- Integrating x*(x-(R+r)/2)^2 from r to v leaves these two square averages.
  have h : (R-r)^2/8*v^2 - negGapPrimitive R r v =
      (R-r)^2/8*r^2 + r*t*((d+t/2)^2+t^2/12) +
        t^2/2*((d+2*t/3)^2+t^2/18) := by
    unfold negGapPrimitive t d
    ring
  apply sub_nonneg.mp
  rw [h]
  positivity

/-- Constant term on a signed moment cell, with its own negative-gap price. -/
def acquisitionSignedA (l u b B g G : ℝ) : ℝ :=
  max 0 (3*B/2+3*u^2/8)*(u+1) +
    (3/2)*((96/25-l)^2/8)*(u-g) + u^3/4 +
    3*jointProductUpper b B g G/2-l/2

/-- Non-Fourier part of the actual four-corner price for the first support box. -/
def acquisitionSignedCap (l u b B g G : ℝ) : ℝ :=
  signedRemainderCellCap (acquisitionSignedA l u b B g G) g
    (1+(((96/25:ℝ)+1)^2/(96/25+1/2))*(u-1))
    (-3*signedRhoBetaUpper l u B-supportK1Radius (96/25) u)
    (-3*signedRhoBetaLower l u b+supportK1Radius (96/25) u)
    0 (1/4) (4097/10000) (167/400) l u

/-- Conservation on one cell. The Fourier intercept enters additively, so a
sharper estimate for a narrower range of indices can use the same corners. -/
theorem StandardizedLaw.acquisition_signed_remainder_cell
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) (n : ℕ) (H c : ℝ)
    {l u b B g G K : ℝ}
    (hS : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ 96/25)
    (hl : 0 < l) (hr : thirdAbsoluteMoment P ∈ Icc l u) (hu : u ≤ 37/20)
    (hb : signedSecondMoment P ∈ Icc b B) (hg : thirdSignedMoment P ∈ Icc g G)
    (hc : c ∈ Icc (4097/10000) (167/400))
    (hQ : 0 < signedCellCurvature g (4097/10000) l)
    (hE : |fourierRemainderE P n H| ≤ K+(1/4)*|H|) :
    conservationRemainder P n H c ≤ K + acquisitionSignedCap l u b B g G := by
  have hgap := hP.countable_negative_gap_charge (boundedSupportGaps P) hS
    (fun j => (boundedSupportGap_endpoints_of_ae_abs_le hS j).1) hl hr.1
    (by positivity : 0 ≤ ((96/25:ℝ)-l)^2/8)
    (fun v hv => negGapPrimitive_div_sq_le_width hl hv.1)
  change 3*(thirdAbsoluteMoment P*supportGapJ1 P-supportGapJ2 P) ≤
    (3/8)*(thirdAbsoluteMoment P)^2*supportGapJ P +
    (3/2)*((96/25-l)^2/8)*(thirdAbsoluteMoment P-thirdSignedMoment P) at hgap
  have hkq := hP.neg_kqMoment_le_max_cubicLoss (integrable_abs_pow_of_ae_abs_le hS 5)
  obtain ⟨hJ0, _, hJ⟩ := hP.supportGapJ_bounds
  have hsq := pow_le_pow_left₀ hP.thirdAbsoluteMoment_pos.le hr.2 2
  have hcu := pow_le_pow_left₀ hP.thirdAbsoluteMoment_pos.le hr.2 3
  have hcoef : 3*signedSecondMoment P/2+3*(thirdAbsoluteMoment P)^2/8 ≤
      max 0 (3*B/2+3*u^2/8) :=
    (by linarith only [hb.2,hsq] : _ ≤ 3*B/2+3*u^2/8).trans (le_max_right _ _)
  have hterm := mul_le_mul hcoef (hJ.trans (by linarith only [hr.2] : _ ≤ u+1)) hJ0 (le_max_left _ _)
  have hwidth := mul_le_mul_of_nonneg_left (sub_le_sub hr.2 hg.1)
    (by positivity : 0 ≤ (3/2:ℝ)*((96/25-l)^2/8))
  have hprod := mul_le_jointProductUpper hb.1 hb.2 hg.1 hg.2
  have hA : 3*signedSecondMoment P*supportGapJ P/2 +
      3*thirdAbsoluteMoment P*supportGapJ1 P-3*supportGapJ2 P-kqMoment P ≤
      acquisitionSignedA l u b B g G := by
    unfold acquisitionSignedA
    linarith only [hgap,hkq,hP.cubicLossMax_nonneg,hterm,hwidth,hcu,hprod,hr.1]
  have hM := (hP.fourthMoment_le_radial hS).trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (sub_le_sub_right hr.2 1) (by norm_num : 0 ≤ ((96/25:ℝ)+1)^2/(96/25+1/2))) 1)
  have hk := hP.k1Moment_mem_Icc_of_support_signed_cell hS (by norm_num) hl.le hr.1 hr.2 hu hb.1 hb.2
  have h := hP.conservationRemainder_le_signedCell n H c (integrable_fourth_of_ae_abs_le hS)
    hA hM hk.1 hk.2 hg.1 (by norm_num) hc.1 hc.2 hl.le hr.1 hr.2 hQ hE
  simpa only [acquisitionSignedCap,signedRemainderCellCap,remainderFourCornerCap,
    remainderCornerCap,zero_add,add_assoc,max_add_add_left] using h

end BerryEsseen
