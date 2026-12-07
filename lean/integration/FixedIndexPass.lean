module

public import integration.FixedIndexQuadratic
public import integration.FourierConservationPrice
public import Sharp.SignedSeed

/-! Interpret a first-pass row for a signed moment box.
The numerical checker sees only its three moment intervals, the two
outward support radii, and the proposed bounds for the threshold and defect. -/

@[expose] public section
open BerryEsseen MeasureTheory Set
open Sharp.ConservationBudget
namespace Sharp.FixedIndex

def absCeiling (v : RationalRange) : ℚ := max (-v.lo) v.hi

private theorem absCeiling_sound {v : RationalRange} {x : ℝ} (h : v.Contains x) :
    |x| ≤ (absCeiling v:ℝ) := by
  unfold absCeiling; push_cast
  exact abs_le.mpr ⟨(by linarith only [h.1,le_max_left (-(v.lo:ℝ)) v.hi]),h.2.trans (le_max_right ..)⟩

def lowPrices (n : ℕ) (c : MomentCell) (L R : ℚ) : LowFrequency.IntegralPrices :=
  LowFrequency.pricesAt n (max L R) (c.fourthCeiling L R) c.gamma.absFloor (absCeiling c.gamma)

def passGuard (c : MomentCell) (L R : ℚ) : Bool :=
  decide (0 < c.rho.lo ∧ absCeiling c.gamma < max L R ∧
    0 < 1-(min (c.fourthCeiling L R) ((max L R)^2)+3)/12*LowFrequency.cutoff^2)

/-- Inputs shared by every conservation pass of one physical moment cell. -/
structure PassContext (n : ℕ) (ceiling : ℚ) (P : ProbabilityMeasure ℝ) (H : ℝ) (c : MomentCell) (L R : ℚ) : Prop where
  score : (RationalRange.mk (4095/10000) ceiling).Contains (optimalConstant n)
  rho_positive : 0 < c.rho.lo
  beta : |signedSecondMoment P| ≤ (absCeiling c.beta:ℝ)
  price : ∀ (high : ℚ), Real.sqrt n*LowFrequency.highIntegralAt n P ≤ (high:ℝ) →
    |fourierRemainderE P n H| ≤ ((lowPrices n c L R).offsetAt n high:ℝ)+((lowPrices n c L R).phaseSlope:ℝ)*|H|

theorem PassContext.of_guard {n : ℕ} (hn : 2 < n) {ceiling : ℚ} {P : ProbabilityMeasure ℝ} {H : ℝ} (f : FirstViolation n P H)
    (bad : esseenConstant < optimalConstant n) {c : MomentCell} {L R : ℚ}
    (cell : SeedProjection c P L R) (upper : optimalConstant n ≤ (ceiling:ℝ))
    (guard : passGuard c L R) : PassContext n ceiling P H c L R := by
  obtain ⟨rho,rad,damp⟩ := of_decide_eq_true guard
  have skew := RationalRange.absFloor_sound cell.firstMoments.moments.2.2
  refine ⟨⟨?_,upper⟩,rho,absCeiling_sound cell.firstMoments.moments.2.1,?_⟩
  · push_cast; linarith only [esseen_enclosure.1,bad]
  · intro high tail
    exact LowFrequency.conservation_price_at hn f.law H cell.radii.global cell.fourth
      (by exact_mod_cast skew.1) ⟨skew.2,absCeiling_sound cell.firstMoments.moments.2.2⟩ rad damp tail

def initialQuadratic (n : ℕ) (c : MomentCell) (L R a r : ℚ) (neg : Bool) : ThresholdQuadratic :=
  let M := c.fourthCeiling L R
  let low := LowFrequency.pricesAt n (max L R) M c.gamma.absFloor (max (-c.gamma.lo) c.gamma.hi)
  let high := HighFrequency.unconditionalAt n (HighFrequency.up M 40)
  let K := c.linearBand L R
  let omega : RationalRange := ⟨-(1/2),2*M/3-1/2⟩
  cornerQuadratic neg a r (max (-c.beta.lo) c.beta.hi) (low.offsetAt n high) low.phaseSlope
    0 K (densityBand 0) omega c.gamma

def checkInitialCell (n : ℕ) (ceiling : ℚ) (c : MomentCell) (L R : ℚ) (b : Bounds) : Bool :=
  checkRectangle ⟨4095/10000,ceiling⟩ c.rho (fun a r neg =>
    b.checkFirstAt n c.rho.lo neg (initialQuadratic n c L R a r neg))

theorem PassContext.first_quadratic_bound {n : ℕ} (hn : 0 < n) {ceiling : ℚ} {P : ProbabilityMeasure ℝ} {H : ℝ} (f : FirstViolation n P H)
    {c : MomentCell} {L R : ℚ} (cell : SeedProjection c P L R) (ctx : PassContext n ceiling P H c L R) :
    ∃ a r : ℚ, (a=4095/10000 ∨ a=ceiling) ∧ (r=c.rho.lo ∨ r=c.rho.hi) ∧
      conservationRemainder P n H (optimalConstant n) ≤
        (initialQuadratic n c L R a r (decide (H<0))).value |H| := by
  let M := c.fourthCeiling L R
  have om := RoundedSupport.omega_bounds f.law f.compact cell.fourth
  have band : (RationalRange.mk (-(1/2)) (2*M/3-1/2)).Contains (supportGapOmega P) := by
    constructor
    · simpa only [Rat.cast_neg,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using om.1
    · simpa only [Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using om.2.1
  have tail := HighFrequency.initial_price_at hn f.law (integrable_fourth_of_ae_abs_le cell.radii.global) cell.fourth
  exact first_quadratic_at hn f ctx.score (by norm_num) cell.firstMoments.moments.1
    ctx.rho_positive.le ctx.beta cell.coefficient band cell.firstMoments.moments.2.2 (ctx.price _ tail)

end Sharp.FixedIndex
