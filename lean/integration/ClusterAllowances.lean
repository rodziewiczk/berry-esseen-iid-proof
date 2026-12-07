module

public import integration.ClusterCut

/-! The last inner step keeps the prices computed before moving the two
endpoints. Its updated gap width is valid in the original movement bound
because that inequality uses the actual endpoints. -/

@[expose] public section
open BerryEsseen MeasureTheory Set
namespace Sharp.ClusterSide

def Geometry.width (z : Geometry) := z.left+z.right
def StripData.jointPrice (s : StripData) (z : Geometry) :=
  let c := s.prices z
  min (6*(s.next z).width) (min c.negRaw c.posRaw)
def StripData.inward (s : StripData) (z : Geometry) :=
  let result := s.next z
  (s.defect-(s.prices z).base)/(6*(1-result.theta)*result.width)
def StripData.outerMass (s : StripData) (z : Geometry) :=
  let c := s.prices z
  min 1 (min (1-c.meanFloor*(s.next z).width) ((s.defect-c.base)/s.jointPrice z))

theorem mean_times_gap {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P) :
    halfAbsMean P*Mixture.signGap P = 1-totalCondVariance P := by
  rw [law.halfAbsMean_eq_signGap_mul_prob,law.one_sub_totalCondVariance_eq]; ring

theorem StripData.allowances {s : StripData} {z : Geometry} {P : ProbabilityMeasure ℝ}
    (law : StandardizedLaw P) {g : BoundedSupportGap P} (hl : g.left < 0) (hr : 0 < g.right)
    (hs : s.Contains P) (prior : z.Contains g) (guard : s.roundGuard z)
    (cap : (s.next z).theta < 1) (joint : 0 < s.jointPrice z) :
    (negNormInward P (-g.left)+posNormInward P g.right ≤ (s.inward z:ℝ)) ∧
    (1-halfAbsMean P*(-g.left+g.right) ≤ (s.outerMass z:ℝ)) := by
  let c := s.prices z
  let last := s.next z
  let δ := negCentralInward P (-g.left)+posCentralInward P g.right
  let m := halfAbsMean P
  let ell := Mixture.signGap P
  let actual := -g.left+g.right
  let W := (last.width:ℝ)
  let price := (s.jointPrice z:ℝ)
  let rem := (s.defect:ℝ)-c.base
  have step := s.round_sound law hl hr hs prior guard
  obtain ⟨_,l,r,t,_,nr,pr,_⟩ :
      c.guard ∧ 0 < s.p.lo ∧ s.p.hi < 1 ∧ z.theta ≤ 1 ∧ 0 < c.move ∧
      0 ≤ c.negRaw ∧ 0 ≤ c.posRaw ∧ 0 < c.cheapest := by
    simpa only [roundGuard,Bool.and_eq_true,decide_eq_true_eq,c] using guard
  have mlo : (c.meanFloor:ℝ) ≤ m := (means_sound law l r t hs.mass prior.variance hs.mean).1.1
  have w : W ≤ actual := by
    dsimp only [W,Geometry.width]; rw [Rat.cast_add]; exact add_le_add step.next.left step.next.right
  have j0 : 0 < price := by dsimp only [price]; exact_mod_cast joint
  have jw : price ≤ 6*W := by
    have h : s.jointPrice z ≤ 6*last.width := min_le_left _ _
    dsimp only [price,W]; exact_mod_cast h
  have jn : price ≤ (c.negRaw:ℝ) := by
    dsimp only [price]
    exact_mod_cast (show s.jointPrice z ≤ c.negRaw from (min_le_right _ _).trans (min_le_left _ _))
  have jp : price ≤ (c.posRaw:ℝ) := by
    dsimp only [price]
    exact_mod_cast (show s.jointPrice z ≤ c.posRaw from (min_le_right _ _).trans (min_le_right _ _))
  have w0 : 0 < W := by linarith only [j0,jw]
  obtain ⟨dn,dp,_,_,_,_,_,_,_⟩ := law.supportGapDefect_ge_joint_and_simultaneous g hl hr
  have d0 : 0 ≤ δ := add_nonneg dn dp
  have m0 : 0 < m := law.halfAbsMean_pos
  have e0 : 0 < ell := Mixture.signGap_pos law
  have mv := mul_nonneg m0.le d0
  have ellId : m*ell = 1-totalCondVariance P := mean_times_gap law
  have paid : 6*actual*(m*δ)+(c.negRaw:ℝ)*negCondVariance P+(c.posRaw:ℝ)*posCondVariance P ≤ rem := by
    have h := step.paid.movement.trans (sub_le_sub_right hs.defect _)
    dsimp only [actual,m,δ,rem,c]; linarith only [h]
  have outerId : 1-m*actual = totalCondVariance P+m*δ := by
    have sum : negSignMeanMag P+posSignMeanMag P = ell := by unfold negSignMeanMag posSignMeanMag; ring
    have ud : δ+actual = ell := by
      unfold δ actual negCentralInward posCentralInward; linarith only [sum]
    linarith only [ellId,congrArg (fun x : ℝ => m*x) ud]
  have wn := mul_le_mul_of_nonneg_right jn (negCondVariance_nonneg P)
  have wp := mul_le_mul_of_nonneg_right jp (posCondVariance_nonneg P)
  have cost := mul_le_mul_of_nonneg_right (show price ≤ 6*actual by linarith only [jw,w]) mv
  have outerJoint : 1-m*actual ≤ rem/price := by
    rw [outerId,← law.posCondVariance_add_negCondVariance]
    apply (le_div_iff₀ j0).mpr
    linarith only [paid,wn,wp,cost]
  have wd := mul_le_mul_of_nonneg_right w mv
  have movement : 6*W*(m*δ) ≤ rem := by
    linarith only [paid,wd,mul_nonneg (by exact_mod_cast nr : (0:ℝ) ≤ c.negRaw) (negCondVariance_nonneg P),
      mul_nonneg (by exact_mod_cast pr : (0:ℝ) ≤ c.posRaw) (posCondVariance_nonneg P)]
  have frac : 0 ≤ δ/ell := div_nonneg d0 e0.le
  have fracId : (δ/ell)*(1-totalCondVariance P) = m*δ := by
    rw [← ellId]; field_simp [e0.ne']
  have mul := mul_le_mul_of_nonneg_left (sub_le_sub_left step.next.variance 1) frac
  have tpos : 0 < 1-(last.theta:ℝ) := sub_pos.mpr (by exact_mod_cast cap)
  have inner : δ/ell ≤ rem/(6*(1-(last.theta:ℝ))*W) := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [fracId] at mul
    linarith only [movement,mul_le_mul_of_nonneg_right mul w0.le]
  constructor
  · unfold negNormInward posNormInward inward; rw [← add_div]
    push_cast; exact inner
  · unfold outerMass; push_cast
    refine le_min ?_ (le_min ?_ outerJoint)
    · linarith only [mul_nonneg m0.le (w0.le.trans w)]
    · exact sub_le_sub_left (mul_le_mul mlo w w0.le m0.le) 1

end Sharp.ClusterSide
