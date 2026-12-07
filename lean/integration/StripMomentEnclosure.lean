module

public import integration.OriginalClusterMoments
public import integration.ProjectionHull

/-! Moment bounds for the next conservation estimate. All intersections
refer to the original marginal, including the Pearson bound on its skew
and the lower skew bound obtained from its support-gap defect. -/

@[expose] public section
open BerryEsseen MeasureTheory Sharp.Fifteen
open Sharp.FixedIndex (commonMass commonMass_contains)
namespace Sharp.ClusterSide

structure StripMomentBounds where
  moments : MomentCell
  fourth : ℚ
  linear : RationalRange

def StripData.encloseMoments (s : StripData) (a : Geometry)
    (base : MomentKind → RationalRange) (seed : StripHull) (rhoUpper betaMax : ℚ) : StripMomentBounds :=
  let raw := fun k => s.originalMomentBand a k (base k)
  let rho := commonMass (raw .rho) ⟨seed.moments.rho.lo, rhoUpper⟩
  let beta := commonMass (commonMass (raw .beta) seed.moments.beta) ⟨-betaMax, betaMax⟩
  let M := min (raw .fourth).hi (min (max s.leftRadius s.rightRadius * rho.hi) seed.fourth)
  let pearson := min rho.hi (RationalRoot.upper (M-1))
  let mean := (firstMoment s.p s.mean a.theta).hi
  let gamma := commonMass (commonMass (raw .gamma) seed.moments.gamma)
    ⟨max (-pearson) (sigmaLower*rho.lo-6*mean-s.defect), pearson⟩
  let cell : MomentCell := ⟨rho,beta,gamma⟩
  ⟨cell,M,commonMass seed.linear (cell.regressionBand M)⟩

structure StripMomentBounds.Contains (b : StripMomentBounds) (P : ProbabilityMeasure ℝ) : Prop where
  moments : b.moments.Contains P
  fourth : fourthMoment P ≤ (b.fourth:ℝ)
  linear : b.linear.Contains (k1Moment P)
  feasible : 1 ≤ b.fourth ∧ 0 ≤ b.moments.residualA b.fourth ∧ 0 ≤ b.moments.residualD b.fourth

theorem StripData.encloseMoments_sound {s : StripData} {a : Geometry} {P : ProbabilityMeasure ℝ}
    (law : StandardizedLaw P) {g : BoundedSupportGap P} (gl : g.left < 0) (gr : 0 < g.right)
    (data : s.Contains P) (prior : a.Contains g) (checks : s.roundGuard a)
    {base : MomentKind → RationalRange} (reference : ∀ k : MomentKind, k.valid s.p (base k))
    {seed : StripHull} {H : ℝ} (seedLaw : seed.Contains P H) (rho₀ : 0 ≤ seed.moments.rho.lo)
    {rhoUpper betaMax : ℚ} (upper : thirdAbsoluteMoment P ≤ (rhoUpper:ℝ))
    (absolute : |signedSecondMoment P| ≤ (betaMax:ℝ)) :
    (s.encloseMoments a base seed rhoUpper betaMax).Contains P := by
  let raw := fun k => s.originalMomentBand a k (base k)
  have hr (k : MomentKind) : (raw k).Contains (k.actual P) :=
    s.originalMoment_sound law gl gr data prior checks k (reference k)
  let rho := commonMass (raw .rho) ⟨seed.moments.rho.lo,rhoUpper⟩
  let beta := commonMass (commonMass (raw .beta) seed.moments.beta) ⟨-betaMax,betaMax⟩
  have r : rho.Contains (thirdAbsoluteMoment P) :=
    commonMass_contains (hr .rho) ⟨seedLaw.moments.1.1,upper⟩
  have b : beta.Contains (signedSecondMoment P) :=
    commonMass_contains (commonMass_contains (hr .beta) seedLaw.moments.2.1)
      ⟨by simpa only [Rat.cast_neg] using (abs_le.mp absolute).1,(abs_le.mp absolute).2⟩
  let M := min (raw .fourth).hi (min (max s.leftRadius s.rightRadius*rho.hi) seed.fourth)
  let radius : ℝ := ((max s.leftRadius s.rightRadius:ℚ):ℝ)
  have radius₀ : 0 ≤ radius :=
    (Rat.cast_nonneg (K:=ℝ)).mpr (data.radii.left_nonneg.trans (le_max_left _ _))
  have radial : fourthMoment P ≤ radius*rho.hi := by
    apply le_trans _ (mul_le_mul_of_nonneg_left r.2 radius₀)
    unfold fourthMoment thirdAbsoluteMoment
    rw [← integral_const_mul]
    apply integral_mono_ae (integrable_fourth_of_ae_abs_le data.radii.global) (law.integrable_abs_cube.const_mul radius)
    filter_upwards [data.radii.global] with x hx
    calc
      x^4 = |x| * |x|^3 := by rw [← abs_four x]; ring
      _ ≤ radius*|x|^3 := mul_le_mul_of_nonneg_right hx (by positivity)
  have four : fourthMoment P ≤ (M:ℝ) := by
    dsimp only [M]; rw [Rat.cast_min,Rat.cast_min,Rat.cast_mul]
    exact le_min (hr .fourth).2 (le_min radial seedLaw.fourth)
  have h4 := integrable_fourth_of_ae_abs_le data.radii.global
  have one : 1 ≤ M := by exact_mod_cast (law.one_le_fourthMoment h4).trans four
  let pearson := min rho.hi (RationalRoot.upper (M-1))
  have skew : |thirdSignedMoment P| ≤ (pearson:ℝ) := by
    dsimp only [pearson]; rw [Rat.cast_min]
    refine le_min ((abs_thirdSignedMoment_le_thirdAbsoluteMoment P).trans r.2) ?_
    apply (law.abs_thirdSignedMoment_le_sqrt_sub_one h4 four).2.trans
    simpa only [Rat.cast_sub,Rat.cast_one] using HighFrequency.sqrt_upper (sub_nonneg.mpr one)
  have guard := checks
  simp only [StripData.roundGuard,Bool.and_eq_true,decide_eq_true_eq] at guard
  let mean := (firstMoment s.p s.mean a.theta).hi
  have hm : halfAbsMean P ≤ (mean:ℝ) :=
    (means_sound law guard.2.1 guard.2.2.1 guard.2.2.2.1 data.mass prior.variance data.mean).1.2
  have chord := law.supportGapJ_bounds.2.1
  have defect := data.defect
  unfold supportGapDefect GapFamily.defect at defect
  change (3+Real.sqrt 10)*thirdAbsoluteMoment P-thirdSignedMoment P-3*supportGapJ P ≤ _ at defect
  have lower : ((sigmaLower*rho.lo-6*mean-s.defect:ℚ):ℝ) ≤ thirdSignedMoment P := by
    push_cast
    linarith only [hm,chord,defect,mul_le_mul_of_nonneg_right sigma_bounds.1 law.thirdAbsoluteMoment_pos.le,
      mul_le_mul_of_nonneg_left r.1 (by norm_num [sigmaLower] : 0 ≤ (sigmaLower:ℝ))]
  let gamma := commonMass (commonMass (raw .gamma) seed.moments.gamma)
    ⟨max (-pearson) (sigmaLower*rho.lo-6*mean-s.defect),pearson⟩
  have signed : gamma.Contains (thirdSignedMoment P) := by
    apply commonMass_contains (commonMass_contains (hr .gamma) seedLaw.moments.2.2)
    exact ⟨by rw [Rat.cast_max,Rat.cast_neg]; exact max_le (abs_le.mp skew).1 lower,(abs_le.mp skew).2⟩
  let cell : MomentCell := ⟨rho,beta,gamma⟩
  have moments : cell.Contains P := ⟨r,b,signed⟩
  have nonneg : 0 ≤ rho.lo := rho₀.trans (le_max_right _ _)
  obtain ⟨left,right,linear⟩ := cell.regression_sound law moments nonneg data.radii four
  exact ⟨moments,four,commonMass_contains seedLaw.linear linear,one,left,right⟩

end Sharp.ClusterSide
