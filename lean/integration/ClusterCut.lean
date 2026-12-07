module

public import integration.ClusterRound
public import integration.GapCharge
public import Sharp.InnerGap

/-! Initial endpoint bounds for a probability strip. Reapplying the cut
after a conservation step always selects the same central support gap. -/

@[expose] public section
open BerryEsseen MeasureTheory Set
namespace Sharp.ClusterSide

def signedBand (p beta : RationalRange) (theta : ℚ) : RationalRange :=
  ⟨max beta.lo (1-2*p.hi-2*(1-p.hi)*theta),min beta.hi (1-2*p.lo+2*p.lo*theta)⟩

theorem signedBand_sound {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    {p beta : RationalRange} {T : ℚ} (mass : p.Contains ((P:Measure ℝ).real (Ioi 0)))
    (prior : beta.Contains (signedSecondMoment P)) (var : totalCondVariance P ≤ (T:ℝ)) (cap : T ≤ 1) :
    (signedBand p beta T).Contains (signedSecondMoment P) := by
  let w := (P (Ioi 0):ℝ)
  have prob : p.Contains w := by simpa only [w,probMeasure_coe_eq_measureReal] using mass
  have wp : w ∈ Ioo (0:ℝ) 1 := by simpa only [w,probMeasure_coe_eq_measureReal] using law.real_positive_weight_mem_Ioo
  have ge := law.signedSecondMoment_ge
  have le := law.signedSecondMoment_le
  change 1-2*w-2*(1-w)*totalCondVariance P ≤ _ at ge
  change _ ≤ 1-2*w+2*w*totalCondVariance P at le
  have t : 0 ≤ 1-(T:ℝ) := sub_nonneg.mpr (by exact_mod_cast cap)
  change ((max _ _:ℚ):ℝ) ≤ _ ∧ _ ≤ ((min _ _:ℚ):ℝ)
  push_cast
  refine ⟨max_le prior.1 ?_,le_min prior.2 ?_⟩
  · nlinarith only [ge,mul_le_mul_of_nonneg_right prob.2 t,mul_le_mul_of_nonneg_left var (sub_nonneg.mpr wp.2.le)]
  · nlinarith only [le,mul_le_mul_of_nonneg_right prob.1 t,mul_le_mul_of_nonneg_left var wp.1.le]

def compulsory (rho gamma : ℚ) := max ((sigmaLower-1)*rho) (sigmaLower*rho-gamma)

private theorem compulsory_sound {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    {rho gamma : ℚ} (hr : (rho:ℝ) ≤ thirdAbsoluteMoment P) (hg : thirdSignedMoment P ≤ (gamma:ℝ)) :
    (compulsory rho gamma:ℝ) ≤ Real.sqrt 10*thirdAbsoluteMoment P-thirdSignedMoment P := by
  have scale := mul_le_mul_of_nonneg_right sigma_bounds.1 law.thirdAbsoluteMoment_pos.le
  have signed : thirdSignedMoment P ≤ thirdAbsoluteMoment P :=
    (le_abs_self _).trans (abs_thirdSignedMoment_le_thirdAbsoluteMoment P)
  unfold compulsory; push_cast
  apply max_le
  · linarith only [signed,scale,mul_le_mul_of_nonneg_left hr (by norm_num [sigmaLower] : 0 ≤ (sigmaLower:ℝ)-1)]
  · linarith only [hg,scale,mul_le_mul_of_nonneg_left hr (by norm_num [sigmaLower] : (0:ℝ) ≤ sigmaLower)]

def StripData.openGap (s : StripData) (z : Geometry) (rho gamma : ℚ) (beta : RationalRange) : Geometry :=
  let b := signedBand s.p beta z.theta
  let extra := compulsory rho gamma-s.defect
  let m := (firstMoment s.p s.mean z.theta).hi
  if 0 < extra then
    ⟨max z.left (InnerGap.root m (-b.hi) extra),max z.right (InnerGap.root m b.lo extra),z.theta⟩
  else z

theorem StripData.openGap_sound {s : StripData} {z : Geometry} {P : ProbabilityMeasure ℝ}
    (law : StandardizedLaw P) {g : BoundedSupportGap P} (hl : g.left < 0) (hr : 0 < g.right)
    (data : s.Contains P) (prior : z.Contains g) (l : 0 < s.p.lo) (r : s.p.hi < 1) (cap : z.theta ≤ 1)
    {rho gamma : ℚ} {beta : RationalRange} (lower : (rho:ℝ) ≤ thirdAbsoluteMoment P)
    (upper : thirdSignedMoment P ≤ (gamma:ℝ)) (signed : beta.Contains (signedSecondMoment P)) :
    (s.openGap z rho gamma beta).Contains g := by
  unfold openGap
  dsimp only
  split
  · rename_i opens
    have bound := compulsory_sound law lower upper
    have extra : (compulsory rho gamma:ℝ)-s.defect ≤
        Real.sqrt 10*thirdAbsoluteMoment P-thirdSignedMoment P-supportGapDefect P :=
      sub_le_sub bound data.defect
    obtain ⟨g',hl',hr',cuts⟩ := GapCharge.central_cuts law
      ((by exact_mod_cast opens : (0:ℝ) < (compulsory rho gamma:ℝ)-s.defect).trans_le extra)
    have eq := g'.eq_of_mem g (x:=(0:ℝ)) ⟨hl',hr'⟩ ⟨hl,hr⟩
    subst g'
    have mean := (means_sound law l r cap data.mass prior.variance data.mean).1.2
    have b := signedBand_sound law data.mass signed prior.variance cap
    have mpos := law.halfAbsMean_pos.trans_le mean
    have apos := neg_pos.mpr hl
    refine ⟨?_,?_,prior.variance⟩
    · change ((max z.left _:ℚ):ℝ) ≤ _; rw [Rat.cast_max]
      apply max_le prior.left (InnerGap.root_sound (by exact_mod_cast mpos) opens apos ?_)
      push_cast
      nlinarith only [extra,cuts.1,mul_le_mul_of_nonneg_right mean (sq_nonneg (-g.left)),
        mul_le_mul_of_nonneg_right b.2 apos.le]
    · change ((max z.right _:ℚ):ℝ) ≤ _; rw [Rat.cast_max]
      apply max_le prior.right (InnerGap.root_sound (by exact_mod_cast mpos) opens hr ?_)
      push_cast
      nlinarith only [extra,cuts.2,mul_le_mul_of_nonneg_right mean (sq_nonneg g.right),
        mul_le_mul_of_nonneg_right b.1 hr.le]
  · exact prior

end Sharp.ClusterSide
