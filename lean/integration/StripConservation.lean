module

public import integration.StripRoundedMoment
public import Sharp.SupportRay
public import Fifteen.ScoreCeiling
import all integration.FixedIndexPass

/-! One conservation update after the strip's central-gap refinement.
The low-frequency bound, the separated-pair bound and the eight corner
tests all act on the same law at its original threshold. -/

@[expose] public section
open BerryEsseen MeasureTheory Set Sharp.Fifteen Sharp.ConservationBudget
namespace Sharp.ClusterSide

/-- Data and numerical side conditions common to every strip of a step.
The two score ceilings have different roles. Support cuts use the global
one, while conservation may use a tighter one depending on the moment. -/
structure StripIndex where
  ray : SupportRay.Envelope
  cap : ℚ
  ceiling : ℚ → ℚ
  valid : ray.valid
  large : 2 < ray.previous + 1

abbrev StripIndex.n (i : StripIndex) := i.ray.previous + 1

def index15 : StripIndex :=
  ⟨SupportRay.fifteen, 861767/2000000, Fifteen.scoreCeiling, by decide +kernel, by decide +kernel⟩

def StripData.lowPrices (s : StripData) (n : ℕ) (b : StripMomentBounds) : LowFrequency.IntegralPrices :=
  let gamma := b.moments.gamma
  LowFrequency.pricesAt n (max s.leftRadius s.rightRadius) b.fourth gamma.absFloor (FixedIndex.absCeiling gamma)

def StripData.highPrice (s : StripData) (n : ℕ) (a : Geometry) (b : StripMomentBounds) : ℚ :=
  let v := s.p.bernoulliVariance.lo
  HighFrequency.wholePeriodsAt n (2*v) (1/v) (s.next a).width b.fourth

def StripData.fourierGuard (s : StripData) (a : Geometry) (b : StripMomentBounds) : Bool :=
  let radius := max s.leftRadius s.rightRadius
  let z := s.next a
  decide (0 < s.p.bernoulliVariance.lo ∧ 0 < z.left ∧ 0 < z.right ∧
    FixedIndex.absCeiling b.moments.gamma < radius ∧ 0 < 1-(min b.fourth (radius^2)+3)/12*LowFrequency.cutoff^2)

theorem StripData.fourier_sound {n : ℕ} (hn : 2 < n) {s : StripData} {a : Geometry} {b : StripMomentBounds}
    {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P) (H : ℝ)
    {g : BoundedSupportGap P} (data : s.Contains P) (bounds : (s.next a).Contains g)
    (moments : b.Contains P) (check : s.fourierGuard a b) :
    let low := s.lowPrices n b
    |fourierRemainderE P n H| ≤ (low.offsetAt n (s.highPrice n a b):ℝ)+(low.phaseSlope:ℝ)*|H| := by
  obtain ⟨prob,left,right,radius,damping⟩ := of_decide_eq_true check
  have supp : ∀ᵐ x ∂(P:Measure ℝ), x ≤ -((s.next a).left:ℝ) ∨ ((s.next a).right:ℝ) ≤ x := by
    have empty : (P:Measure ℝ) (Ioo (-(-g.left)) g.right) = 0 := by simpa only [neg_neg] using g.measure_gap
    filter_upwards [measure_Ioo_eq_zero_iff_ae_le_or_ge.mp empty] with x side
    exact side.imp (fun hx => by linarith only [hx,bounds.left]) (fun hx => bounds.right.trans hx)
  have separated := HighFrequency.gap_pair law left right supp data.mass prob
  have high := separated.whole_price_at (n:=n) (by omega) law (integrable_fourth_of_ae_abs_le data.radii.global) moments.fourth
  have skew := RationalRange.absFloor_sound moments.moments.2.2
  exact LowFrequency.conservation_price_at hn law H data.radii.global moments.fourth
    (by exact_mod_cast skew.1) ⟨skew.2,FixedIndex.absCeiling_sound moments.moments.2.2⟩ radius damping high

def StripData.checkConservation (s : StripData) (a : Geometry) (b : StripMomentBounds)
    (old new : Bounds) (i : StripIndex := index15) : Bool :=
  let n := i.n
  let m := b.moments
  let low := s.lowPrices n b
  checkRectangle ⟨4095/10000,i.ceiling m.rho.lo⟩ m.rho (fun C r neg => new.checkNextAt n old neg
    (cornerQuadratic neg C r (FixedIndex.absCeiling m.beta) (low.offsetAt n (s.highPrice n a b)) low.phaseSlope
      (old.correctionAt n r) b.linear (densityBand (old.factorAt n)) (s.omegaBand a b) m.gamma))

theorem StripData.conservation_sound {i : StripIndex} {s : StripData} {a : Geometry} {b : StripMomentBounds}
    {old new : Bounds} {P : ProbabilityMeasure ℝ} {H : ℝ} (f : FixedIndex.FirstViolation i.n P H)
    (bad : esseenConstant < optimalConstant i.n) {g : BoundedSupportGap P}
    (gl : g.left < 0) (gr : 0 < g.right) (data : s.Contains P) (prior : a.Contains g)
    (checks : s.roundGuard a) (moments : b.Contains P) (outer : 1-halfAbsMean P*(-g.left+g.right) ≤ (s.outerMass a:ℝ))
    (fourier : s.fourierGuard a b) (previous : old.Contains (supportGapDefect P) H)
    (pos : 0 ≤ b.moments.rho.lo) (ceiling : optimalConstant i.n ≤ (i.ceiling b.moments.rho.lo:ℝ))
    (checked : s.checkConservation a b old new i) :
    new.Contains (supportGapDefect P) H := by
  have next := (s.round_sound f.law gl gr data prior checks).next
  have omega := s.omegaBand_sound f.law f.compact gl gr data prior checks moments outer
  have score : (RationalRange.mk (4095/10000) (i.ceiling b.moments.rho.lo)).Contains (optimalConstant i.n) :=
    ⟨by push_cast; linarith only [esseen_enclosure.1,bad],ceiling⟩
  exact next_checked_bounds_at (by have hi : 2 < i.n := i.large; omega) f bad score (by norm_num) moments.moments.1 pos
    (FixedIndex.absCeiling_sound moments.moments.2.1) moments.linear omega moments.moments.2.2
    (s.fourier_sound i.large f.law H data next moments fourier) previous checked

end Sharp.ClusterSide
