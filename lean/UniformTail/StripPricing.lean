module

public import UniformTail.WholeFourier
public import UniformTail.ConservationFloor
public import integration.StripConservation
import all integration.FixedIndexPass

/-! A strip refinement has its own gap and moment bounds. A single set of
Fourier and conservation prices applies at every sample size above its floor.
The resulting defect enclosure retains the factor of the actual sample size. -/

@[expose] public section
open Real MeasureTheory Set BerryEsseen Sharp.ConservationBudget Sharp.ClusterSide
namespace Sharp.UniformTail

def stripPriceCheck (N : ℕ) (s : StripData) (a : Geometry) (b : StripMomentBounds) : Bool :=
  let skew := b.moments.gamma
  let v := s.p.bernoulliVariance.lo
  fourierFloorCheck (max s.leftRadius s.rightRadius) b.fourth skew.absFloor (FixedIndex.absCeiling skew) &&
    wholeCheck N (2*v) (s.next a).width b.fourth && decide (0 < RationalRoot.lower (N:ℚ))

theorem strip_fourier {N n : ℕ} (hN : 2 < N) (hn : N ≤ n)
    {s : StripData} {a : Geometry} {b : StripMomentBounds}
    {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P) (H : ℝ)
    {g : BoundedSupportGap P} (data : s.Contains P) (bounds : (s.next a).Contains g)
    (moments : b.Contains P) (regular : s.fourierGuard a b) (uniform : stripPriceCheck N s a b) :
    let low := s.lowPrices N b
    |fourierRemainderE P n H| ≤ (low.offsetAt N (s.highPrice N a b):ℝ)+(low.phaseSlope:ℝ)*|H| := by
  obtain ⟨prob,left,right,radius,damping⟩ := of_decide_eq_true regular
  simp only [stripPriceCheck,Bool.and_eq_true,decide_eq_true_eq] at uniform
  have supp : ∀ᵐ x ∂(P:Measure ℝ), x ≤ -((s.next a).left:ℝ) ∨ ((s.next a).right:ℝ) ≤ x := by
    have gap : (P:Measure ℝ) (Ioo (-(-g.left)) g.right) = 0 := by simpa only [neg_neg] using g.measure_gap
    filter_upwards [measure_Ioo_eq_zero_iff_ae_le_or_ge.mp gap] with x side
    exact side.imp (fun hx => by linarith only [hx,bounds.left]) (fun hx => bounds.right.trans hx)
  have pair := HighFrequency.gap_pair law left right supp data.mass prob
  have high := whole_at_floor (by omega : 0 < N) hn law
    (integrable_fourth_of_ae_abs_le data.radii.global) pair moments.fourth uniform.1.2
  have skew := RationalRange.absFloor_sound moments.moments.2.2
  exact conservation_fourier hN hn law H data.radii.global moments.fourth
    (by exact_mod_cast skew.1) ⟨skew.2,FixedIndex.absCeiling_sound moments.moments.2.2⟩
    radius damping uniform.1.1 uniform.2 high

theorem strip_conservation {i : StripIndex} {n : ℕ} (hn : i.n ≤ n)
    {s : StripData} {a : Geometry} {b : StripMomentBounds} {old new : Bounds}
    {P : ProbabilityMeasure ℝ} {H : ℝ} (f : FixedIndex.FirstViolation n P H)
    (bad : esseenConstant < optimalConstant n) {g : BoundedSupportGap P}
    (gl : g.left < 0) (gr : 0 < g.right) (data : s.Contains P) (prior : a.Contains g)
    (checks : s.roundGuard a) (moments : b.Contains P) (outer : 1-halfAbsMean P*(-g.left+g.right) ≤ (s.outerMass a:ℝ))
    (regular : s.fourierGuard a b) (uniform : stripPriceCheck i.n s a b)
    (previous : (atActual old i.n n).Contains (supportGapDefect P) H)
    (pos : 0 ≤ b.moments.rho.lo) (ceiling : optimalConstant n ≤ (i.ceiling b.moments.rho.lo:ℝ))
    (checked : s.checkConservation a b old new i) : (atActual new i.n n).Contains (supportGapDefect P) H := by
  have next := (s.round_sound f.law gl gr data prior checks).next
  have charge := s.omegaBand_sound f.law f.compact gl gr data prior checks moments outer
  have score : (RationalRange.mk (4095/10000) (i.ceiling b.moments.rho.lo)).Contains (optimalConstant n) :=
    ⟨by push_cast; linarith only [esseen_enclosure.1,bad],ceiling⟩
  exact next_bounds (Nat.zero_lt_succ i.ray.previous) hn f bad score (by norm_num)
    moments.moments.1 pos (FixedIndex.absCeiling_sound moments.moments.2.1)
    moments.linear charge moments.moments.2.2 (strip_fourier i.large hn f.law H data next moments regular uniform)
    previous checked

end Sharp.UniformTail
#print axioms Sharp.UniformTail.strip_conservation
