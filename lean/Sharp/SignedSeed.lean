module

public import Sharp.FixedIndexContact
public import Sharp.GaussianRayEnvelope
public import Sharp.SeedFeasibility
public import Sharp.EsseenConstant

/-! A checked signed ray excludes every support point beyond its endpoint
for the actual maximizing law. The two radii then enclose the fourth moment
and the coefficient used in the Fourier estimate. -/

@[expose] public section
noncomputable section
open BerryEsseen MeasureTheory
namespace Sharp.FixedIndex

private theorem outside_ray {e : SupportRay.Envelope} (valid : e.valid) {P : ProbabilityMeasure ℝ} {H t x : ℝ} (first : FirstViolation (e.previous+1) P H)
    (bad : esseenConstant < optimalConstant (e.previous+1)) (point : t ∈ (P:Measure ℝ).support)
    {positive : Bool} (ht : t = (SupportRay.direction positive:ℝ)*x) (ha : |t| = x)
    {rho beta radius : ℚ} (check : e.check positive rho beta radius)
    (r : thirdAbsoluteMoment P ≤ rho) (b : signedSecondMoment P*t ≤ (beta:ℝ)*x)
    (hx : x ≤ 13/3) : x < (radius:ℝ) := by
  by_contra! lower
  have header := of_decide_eq_true (Bool.and_eq_true_iff.mp check).1
  have one : (1:ℝ) ≤ x := (show (1:ℝ) ≤ (radius:ℝ) by exact_mod_cast header.1).trans lower
  have scalar := SupportRay.Envelope.sound check lower hx
  have g : predecessorGaussianTerm (e.previous+1) H t ≤ e.gaussianCap positive x := by
    rw [ht]; exact SupportRay.Envelope.gaussian_bound valid positive one H
  have gn : 0 ≤ e.gaussianCap positive x := mul_nonneg
    (pow_nonneg ((Rat.cast_nonneg (K:=ℝ)).mpr (of_decide_eq_true valid).2.2.2.1) 3) (SupportRay.Envelope.inner_nonnegative valid positive one)
  have c₀ : (0:ℝ) < SupportRay.score := by norm_num [SupportRay.score]
  have e₀ : (0:ℝ) ≤ e.excess := (Rat.cast_nonneg (K:=ℝ)).mpr (of_decide_eq_true valid).2.2.2.2.2
  have c : (SupportRay.score:ℝ) ≤ optimalConstant (e.previous+1) := by
    norm_num [SupportRay.score]
    linarith only [esseen_enclosure.1,bad]
  have qneg : e.momentCap rho beta x ≤ 0 := by
    by_contra! pos
    linarith only [gn,scalar,mul_pos c₀ pos]
  have scale := (mul_le_mul_of_nonneg_left (SupportRay.Envelope.excess_bound valid) first.law.thirdAbsoluteMoment_pos.le).trans
    (mul_le_mul_of_nonneg_right r e₀)
  have sq : t^2=x^2 := by rw [← sq_abs t,ha]
  have price : -|t|^3+3/2*thirdAbsoluteMoment P*t^2+3*signedSecondMoment P*t+
      thirdAbsoluteMoment P*supportScaleExcess (↑(e.previous+1:ℕ)) ≤ e.momentCap rho beta x := by
    rw [ha,sq]
    unfold SupportRay.Envelope.momentCap
    rw [Nat.cast_add_one]
    linarith only [scale,mul_le_mul_of_nonneg_right r (sq_nonneg x),b]
  have paid := (mul_le_mul_of_nonneg_left price (c₀.le.trans c)).trans
    (mul_le_mul_of_nonpos_right c qneg)
  linarith only [first.contact t point,g,paid,scalar]

theorem FirstViolation.signed_support_from_rays {e : SupportRay.Envelope} (valid : e.valid) {P : ProbabilityMeasure ℝ} {H : ℝ} (first : FirstViolation (e.previous+1) P H)
    (bad : esseenConstant < optimalConstant (e.previous+1))
    (coarse : ∀ t ∈ (P:Measure ℝ).support, |t| < 13/3)
    {r b : RationalRange} {L R : ℚ} (rho : r.Contains (thirdAbsoluteMoment P))
    (beta : b.Contains (signedSecondMoment P))
    (neg : e.check false r.hi (-b.lo) L) (pos : e.check true r.hi b.hi R) :
    SignRadii P L R := by
  have nonneg {sg : Bool} {r b d : ℚ} (h : e.check sg r b d) : 0 ≤ d :=
    (by norm_num : (0:ℚ) ≤ 1).trans (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1).1
  have ae : ∀ᵐ t ∂(P:Measure ℝ), t ∈ (P:Measure ℝ).support := by
    rw [ae_iff]; exact Measure.measure_compl_support
  refine ⟨nonneg neg,nonneg pos,?_,?_⟩
  · filter_upwards [ae] with t point ht
    have eq : t = (SupportRay.direction false:ℝ)*|t| := by simp [SupportRay.direction,abs_of_neg ht]
    refine (outside_ray valid first bad point eq rfl neg rho.2 ?_ (coarse t point).le).le
    rw [Rat.cast_neg,abs_of_neg ht]
    nlinarith only [mul_le_mul_of_nonpos_right beta.1 ht.le]
  · filter_upwards [ae] with t point ht
    have eq : t = (SupportRay.direction true:ℝ)*|t| := by simp [SupportRay.direction,abs_of_pos ht]
    refine (outside_ray valid first bad point eq rfl pos rho.2 ?_ (coarse t point).le).le
    rw [abs_of_pos ht]
    exact mul_le_mul_of_nonneg_right beta.2 ht.le

end Sharp.FixedIndex

namespace Sharp

structure SeedProjection (c : MomentCell) (P : ProbabilityMeasure ℝ) (left right : ℚ) : Prop where
  firstMoments : c.Projected P
  radii : SignRadii P left right
  positive : c.positive.FourthBounds right c.meanBand.hi (posThirdMoment P) (posFourthMoment P)
  negative : c.negative.FourthBounds left c.meanBand.hi (negThirdMoment P) (negFourthMoment P)
  fourth : fourthMoment P ≤ c.fourthCeiling left right
  meanSq : c.meanFloor^2 ≤ c.massBand.bernoulliVariance.hi
  fourthFloor : (c.fourthFloor left right:ℝ) ≤ fourthMoment P
  residualA : 0 ≤ c.residualA (c.fourthCeiling left right)
  residualD : 0 ≤ c.residualD (c.fourthCeiling left right)
  coefficient : (c.linearBand left right).Contains (k1Moment P)

theorem SeedProjection.of_radii {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    {c : MomentCell} (h : c.Contains P) (rho : 0 ≤ c.rho.lo)
    {L R : ℚ} (rad : SignRadii P L R) : SeedProjection c P L R := by
  obtain ⟨p,n,total⟩ := MomentCell.fourth_sound law h rad
  obtain ⟨mean,floor,_⟩ := MomentCell.feasible law h rho rad
  obtain ⟨a,d,_⟩ := MomentCell.regression_sound law h rho rad total
  exact ⟨c.project law h,rad,p,n,total,mean,floor,a,d,MomentCell.linear_sound law h rho rad⟩

end Sharp
