module

public import integration.SeedFeedback
public import integration.FourierConservationPrice
public import Sharp.SignedSeed

/-! Project a previously certified defect bound back onto the support
and probability of the same law. The clipped covariance interval is
also tested when no positive central gap is available. -/

@[expose] public section
open BerryEsseen MeasureTheory Set
namespace Sharp.FixedIndex

structure FeedbackInputs where
  mass : RationalRange
  omega : RationalRange
  high : ℚ
  geometry : Bool

def FeedbackInputs.possible (v : FeedbackInputs) : Bool :=
  v.geometry && decide (v.mass.lo ≤ v.mass.hi ∧ v.omega.lo ≤ v.omega.hi)

def momentFeedback (n : ℕ) (c : MomentCell) (L R d : ℚ) : FeedbackInputs :=
  let M := c.fourthCeiling L R
  let broad := HighFrequency.unconditionalAt n (HighFrequency.up M 40)
  let ey := ((3+sigmaLower)*c.rho.lo+2*c.gamma.lo-d)/6
  let lo := max (-(1/2)) (((max 0 ey)^2-1)/2)
  let hi := 2*M/3-1/2
  let g := c.innerGap d
  if 0 < g.left ∧ 0 < g.right then
    let p := g.massRange c.meanBand.hi c.massBand
    let v := p.bernoulliVariance.lo
    let weight := c.meanFloor*(g.left+g.right)
    let top := c.rightTop R g
    let refined := HighFrequency.wholePeriodsAt n (2*v) (1/v) (g.left+g.right) M
    ⟨p,⟨max lo ((weight*g.right^2+(1-weight)*(min g.left g.right)^2-1)/2),
      min hi ((weight*top^2+(1-weight)*(max L R)^2-1)/2)⟩,
      if 0 < v then min broad refined else broad,
      decide (g.left ≤ c.leftTop L ∧ g.right ≤ top ∧ weight ≤ 1)⟩
  else ⟨c.massBand,⟨lo,hi⟩,broad,true⟩

structure FeedbackInputs.Contains (v : FeedbackInputs) (n : ℕ) (P : ProbabilityMeasure ℝ) : Prop where
  geometry : v.geometry = true
  mass : v.mass.Contains ((P:Measure ℝ).real (Ioi 0))
  omega : v.omega.Contains (supportGapOmega P)
  tail : Real.sqrt n*LowFrequency.highIntegralAt n P ≤ (v.high:ℝ)

theorem FeedbackInputs.Contains.possible {n : ℕ} {v : FeedbackInputs} {P : ProbabilityMeasure ℝ}
    (h : v.Contains n P) : v.possible := by
  simp only [FeedbackInputs.possible,h.geometry,Bool.true_and,decide_eq_true_eq]
  exact ⟨by exact_mod_cast h.mass.1.trans h.mass.2,by exact_mod_cast h.omega.1.trans h.omega.2⟩

theorem feedback_inputs {n : ℕ} (hn : 0 < n) {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    (compact : IsCompact (P:Measure ℝ).support) {c : MomentCell} {L R d : ℚ}
    (cell : SeedProjection c P L R) (paid : supportGapDefect P ≤ (d:ℝ)) :
    (momentFeedback n c L R d).Contains n P := by
  let M := c.fourthCeiling L R
  let ey := ((3+sigmaLower)*c.rho.lo+2*c.gamma.lo-d)/6
  let lo := max (-(1/2)) (((max 0 ey)^2-1)/2)
  let hi := 2*M/3-1/2
  have root : (sigmaLower:ℝ) ≤ Real.sqrt 10 := by
    norm_num [sigmaLower]; nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 10),Real.sqrt_nonneg 10]
  have coeff : (0:ℝ) ≤ 3+sigmaLower := by norm_num [sigmaLower]
  have jump := mul_le_mul cell.firstMoments.moments.1.1 (le_refl (3+(sigmaLower:ℝ))) coeff
    law.thirdAbsoluteMoment_pos.le
  have increase := mul_le_mul_of_nonneg_right root law.thirdAbsoluteMoment_pos.le
  have average : (ey:ℝ) ≤ ((3+Real.sqrt 10)*thirdAbsoluteMoment P+2*thirdSignedMoment P-supportGapDefect P)/6 := by
    dsimp only [ey]; push_cast
    linarith only [jump,increase,cell.firstMoments.moments.2.2.1,paid]
  obtain ⟨bot,top,mean⟩ := RoundedSupport.omega_bounds law compact cell.fourth
  have lower : (lo:ℝ) ≤ supportGapOmega P := by
    dsimp only [lo]; push_cast
    exact max_le bot (mean _ average)
  have upper : supportGapOmega P ≤ (hi:ℝ) := by simpa [hi,M] using top
  have h4 := integrable_fourth_of_ae_abs_le cell.radii.global
  have broad := HighFrequency.initial_price_at hn law h4 cell.fourth
  unfold momentFeedback
  dsimp only
  split
  · rename_i opened
    let g := c.innerGap d
    let p := g.massRange c.meanBand.hi c.massBand
    have cuts := (MomentCell.seed_gap law cell.firstMoments.moments).2 d paid
    obtain ⟨mass,a,b,w,small,large⟩ := c.feedback_geometry law compact cell.firstMoments.moments
      cell.radii paid opened.1 opened.2
    refine ⟨decide_eq_true ⟨a,b,w⟩,mass,⟨?_,?_⟩,?_⟩
    · rw [Rat.cast_max]; exact max_le lower small
    · rw [Rat.cast_min]; exact le_min upper large
    · split
      · rename_i var
        exact HighFrequency.refined_price_at hn law h4 cell.fourth opened.1 opened.2 cuts mass var
      · exact broad
  · exact ⟨rfl,cell.firstMoments.mass,⟨lower,upper⟩,broad⟩

end Sharp.FixedIndex
