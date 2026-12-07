module

public import UniformTail.WholeFourier
public import UniformTail.ConservationFloor
public import integration.FixedIndexProjection
import all integration.FixedIndexPass

/-! A moment box supplies the constants for eight conservation passes.
Its moments, covariance and Fourier estimates all concern the same law
at n. Only the rational upper-bound computations use the floor N. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set BerryEsseen Sharp.ConservationBudget Sharp.FixedIndex
namespace Sharp.UniformTail

def contextCheck (N : ℕ) (c : MomentCell) (L R : ℚ) : Bool :=
  let M := c.fourthCeiling L R
  decide (0 < RationalRoot.lower (N:ℚ) ∧ initialCheck N M ∧
    fourierFloorCheck (max L R) M c.gamma.absFloor (absCeiling c.gamma))

structure ProjectionContext (N n : ℕ) (cap : ℚ) (P : ProbabilityMeasure ℝ) (H : ℝ)
    (c : MomentCell) (L R : ℚ) : Prop where
  score : (RationalRange.mk (4095/10000) cap).Contains (optimalConstant n)
  rho : 0 < c.rho.lo
  beta : |signedSecondMoment P| ≤ (absCeiling c.beta:ℝ)
  broad : initialCheck N (c.fourthCeiling L R)
  fourier : ∀ q : ℚ, Real.sqrt n*LowFrequency.highIntegralAt n P ≤ (q:ℝ) →
    |fourierRemainderE P n H| ≤ ((lowPrices N c L R).offsetAt N q:ℝ)+((lowPrices N c L R).phaseSlope:ℝ)*|H|

theorem ProjectionContext.make {N n : ℕ} (hN : 2 < N) (hn : N ≤ n) {cap : ℚ}
    {P : ProbabilityMeasure ℝ} {H : ℝ} (f : FirstViolation n P H) (bad : esseenConstant < optimalConstant n)
    {c : MomentCell} {L R : ℚ} (cell : SeedProjection c P L R) (upper : optimalConstant n ≤ (cap:ℝ))
    (guard : passGuard c L R) (safe : contextCheck N c L R) : ProjectionContext N n cap P H c L R := by
  obtain ⟨rho,rad,damp⟩ := of_decide_eq_true guard
  obtain ⟨root,broad,low⟩ := of_decide_eq_true safe
  have skew := RationalRange.absFloor_sound cell.firstMoments.moments.2.2
  refine ⟨⟨?_,upper⟩,rho,FixedIndex.absCeiling_sound cell.firstMoments.moments.2.1,broad,?_⟩
  · push_cast; linarith only [esseen_enclosure.1,bad]
  · intro q tail
    exact conservation_fourier hN hn f.law H cell.radii.global cell.fourth (by exact_mod_cast skew.1)
      ⟨skew.2,FixedIndex.absCeiling_sound cell.firstMoments.moments.2.2⟩ rad damp low root tail

theorem ProjectionContext.first {N n : ℕ} (hN : 0 < N) (hn : N ≤ n) {cap : ℚ} {P : ProbabilityMeasure ℝ}
    {H : ℝ} (f : FirstViolation n P H) (bad : esseenConstant < optimalConstant n) {c : MomentCell} {L R : ℚ}
    (cell : SeedProjection c P L R) (ctx : ProjectionContext N n cap P H c L R) {b : Bounds}
    (checked : checkInitialCell N cap c L R b) : (atActual b N n).Contains (supportGapDefect P) H := by
  let M := c.fourthCeiling L R
  have om := RoundedSupport.omega_bounds f.law f.compact cell.fourth
  have band : (RationalRange.mk (-(1/2)) (2*M/3-1/2)).Contains (supportGapOmega P) := by
    constructor
    · simpa only [Rat.cast_neg,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using om.1
    · simpa only [Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using om.2.1
  have tail := initial_high hN hn f.law (integrable_fourth_of_ae_abs_le cell.radii.global) cell.fourth ctx.broad
  exact first_bounds hN hn f bad ctx.score (by norm_num) cell.firstMoments.moments.1 ctx.rho.le
    ctx.beta cell.coefficient band cell.firstMoments.moments.2.2 (ctx.fourier _ tail) checked

def feedbackCheck (N : ℕ) (c : MomentCell) (L R d : ℚ) : Bool :=
  let g := c.innerGap d
  let p := g.massRange c.meanBand.hi c.massBand
  let v := p.bernoulliVariance.lo
  if 0 < g.left ∧ 0 < g.right ∧ 0 < v then wholeCheck N (2*v) (g.left+g.right) (c.fourthCeiling L R) else true

theorem feedback_inputs_at_floor {N n : ℕ} (hN : 0 < N) (hn : N ≤ n) {P : ProbabilityMeasure ℝ}
    (law : StandardizedLaw P) (compact : IsCompact (P:Measure ℝ).support) {c : MomentCell} {L R d : ℚ}
    (cell : SeedProjection c P L R) (paid : supportGapDefect P ≤ (d:ℝ))
    (broad : initialCheck N (c.fourthCeiling L R)) (safe : feedbackCheck N c L R d) :
    (momentFeedback N c L R d).Contains n P := by
  have geometric := feedback_inputs hN law compact cell paid
  refine ⟨geometric.geometry,geometric.mass,geometric.omega,?_⟩
  have h4 := integrable_fourth_of_ae_abs_le cell.radii.global
  have first := initial_high hN hn law h4 cell.fourth broad
  unfold momentFeedback
  dsimp only
  split
  · rename_i opened
    let g := c.innerGap d
    let p := g.massRange c.meanBand.hi c.massBand
    have cuts := (MomentCell.seed_gap law cell.firstMoments.moments).2 d paid
    have mass := (c.feedback_geometry law compact cell.firstMoments.moments cell.radii paid opened.1 opened.2).1
    split
    · rename_i var
      have gate : 0 < g.left ∧ 0 < g.right ∧ 0 < p.bernoulliVariance.lo := ⟨opened.1,opened.2,var⟩
      have sc : wholeCheck N (2*p.bernoulliVariance.lo) (g.left+g.right) (c.fourthCeiling L R) := by
        unfold feedbackCheck at safe
        change (if 0 < g.left ∧ 0 < g.right ∧ 0 < p.bernoulliVariance.lo then _ else _) = true at safe
        rwa [ite_eq_left gate] at safe
      exact refined_high hN hn law h4 cell.fourth opened.1 opened.2 cuts mass var broad sc
    · exact first
  · exact first

end Sharp.UniformTail
#print axioms Sharp.UniformTail.feedback_inputs_at_floor
