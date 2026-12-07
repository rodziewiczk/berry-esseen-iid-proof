module

public import integration.ClusterMeans
public import Sharp.FourierTailPrices

/-! One iteration of the inner loop of `clusters.acquire`. The two gap
endpoints belong to the same fixed law throughout the iteration. -/

@[expose] public section
open BerryEsseen MeasureTheory Set
namespace Sharp.ClusterSide

structure StripData where
  p : RationalRange
  mean : RationalRange
  defect : ℚ
  leftRadius : ℚ
  rightRadius : ℚ

structure StripData.Contains (s : StripData) (P : ProbabilityMeasure ℝ) : Prop where
  mass : s.p.Contains ((P:Measure ℝ).real (Ioi 0))
  mean : s.mean.Contains (halfAbsMean P)
  defect : supportGapDefect P ≤ (s.defect:ℝ)
  radii : SignRadii P s.leftRadius s.rightRadius

structure Geometry where
  left : ℚ
  right : ℚ
  theta : ℚ
  deriving DecidableEq

structure Geometry.Contains (z : Geometry) {P : ProbabilityMeasure ℝ} (g : BoundedSupportGap P) : Prop where
  left : (z.left:ℝ) ≤ -g.left
  right : (z.right:ℝ) ≤ g.right
  variance : totalCondVariance P ≤ (z.theta:ℝ)

def StripData.prices (s : StripData) (z : Geometry) : Prices :=
  ⟨s.p, (firstMoment s.p s.mean z.theta).lo,
   ⟨z.left, (signMean s.p z.theta).lo, s.leftRadius⟩,
   ⟨z.right, (signMean (complement s.p) z.theta).lo, s.rightRadius⟩⟩

def Prices.cheapest (c : Prices) := min c.negative c.positive

def StripData.next (s : StripData) (z : Geometry) : Geometry :=
  let c := s.prices z
  let rem := s.defect-c.base
  let shift := rem/c.move
  ⟨max z.left (HighFrequency.down (c.lower.mean-shift) (10^8)),
   max z.right (HighFrequency.down (c.upper.mean-shift) (10^8)),
   min z.theta (HighFrequency.up (rem/c.cheapest) (10^8))⟩

def StripData.roundGuard (s : StripData) (z : Geometry) : Bool :=
  let c := s.prices z
  c.guard && decide (0 < s.p.lo ∧ s.p.hi < 1 ∧ z.theta ≤ 1 ∧
    0 < c.move ∧ 0 ≤ c.negRaw ∧ 0 ≤ c.posRaw ∧ 0 < c.cheapest)

/-- All terms in the two certificates are measured on the original law.
A negative remaining defect excludes it. With zero remaining defect
the variance estimate forces both one-sided variances to vanish. -/
structure RoundBounds (s : StripData) (z : Geometry) {P : ProbabilityMeasure ℝ}
    (g : BoundedSupportGap P) : Prop where
  paid : (s.prices z).Paid P g
  remaining : 0 ≤ s.defect-(s.prices z).base
  shift : negCentralInward P (-g.left)+posCentralInward P g.right ≤
    (((s.defect-(s.prices z).base)/(s.prices z).move:ℚ):ℝ)
  variance : totalCondVariance P ≤ (((s.defect-(s.prices z).base)/(s.prices z).cheapest:ℚ):ℝ)
  next : (s.next z).Contains g

theorem StripData.round_sound {s : StripData} {z : Geometry} {P : ProbabilityMeasure ℝ}
    (law : StandardizedLaw P) {g : BoundedSupportGap P} (hl : g.left < 0) (hr : 0 < g.right)
    (data : s.Contains P) (prior : z.Contains g) (checks : s.roundGuard z) : RoundBounds s z g := by
  let c := s.prices z
  obtain ⟨guard, l, r, cap, move, nRaw, pRaw, cheapest⟩ :
      c.guard ∧ 0 < s.p.lo ∧ s.p.hi < 1 ∧ z.theta ≤ 1 ∧ 0 < c.move ∧
      0 ≤ c.negRaw ∧ 0 ≤ c.posRaw ∧ 0 < c.cheapest := by
    simpa only [roundGuard,Bool.and_eq_true,decide_eq_true_eq,c] using checks
  obtain ⟨m,n,p⟩ := means_sound law l r cap data.mass prior.variance data.mean
  have bounds : c.Contains P g :=
    ⟨data.mass,m.1,prior.left,prior.right,n.1,p.1,data.radii⟩
  have paid := c.sound law g hl hr bounds guard
  obtain ⟨dn,dp,_,_,_,_,_,_,_⟩ := law.supportGapDefect_ge_joint_and_simultaneous g hl hr
  have total := law.posCondVariance_add_negCondVariance
  have vN := negCondVariance_nonneg P
  have vP := posCondVariance_nonneg P
  have smallN := mul_le_mul_of_nonneg_right
    (show (c.cheapest:ℝ) ≤ (c.negative:ℝ) by exact_mod_cast min_le_left _ _) vN
  have smallP := mul_le_mul_of_nonneg_right
    (show (c.cheapest:ℝ) ≤ (c.positive:ℝ) by exact_mod_cast min_le_right _ _) vP
  have cheap : (0:ℝ) < c.cheapest := by exact_mod_cast cheapest
  have vbound : (c.cheapest:ℝ)*totalCondVariance P ≤ (s.defect:ℝ)-c.base := by
    rw [← total,mul_add]
    linarith only [smallN,smallP,paid.variances,data.defect]
  have rem : 0 ≤ s.defect-c.base := by
    exact_mod_cast (mul_nonneg cheap.le (totalCondVariance_nonneg P)).trans vbound
  have theta : totalCondVariance P ≤ (((s.defect-c.base)/c.cheapest:ℚ):ℝ) := by
    push_cast; apply (le_div_iff₀ cheap).mpr; simpa only [mul_comm] using vbound
  obtain ⟨eL,eR,_,_,_,_,_,_⟩ := of_decide_eq_true guard
  have w0 : (0:ℝ) ≤ (c.lower.edge:ℝ)+(c.upper.edge:ℝ) := by exact_mod_cast add_nonneg eL eR
  have movement : (c.move:ℝ) ≤ 6*halfAbsMean P*(-g.left+g.right) := by
    unfold Prices.move; push_cast
    nlinarith only [mul_le_mul bounds.mean (add_le_add bounds.left bounds.right) w0 law.halfAbsMean_pos.le]
  have disp := mul_le_mul_of_nonneg_right movement (add_nonneg dn dp)
  have shift : negCentralInward P (-g.left)+posCentralInward P g.right ≤
      (((s.defect-c.base)/c.move:ℚ):ℝ) := by
    push_cast; apply (le_div_iff₀ (by exact_mod_cast move : (0:ℝ) < c.move)).mpr
    rw [mul_comm]
    linarith only [paid.movement,disp,data.defect,
      mul_nonneg (by exact_mod_cast nRaw : (0:ℝ) ≤ c.negRaw) vN,
      mul_nonneg (by exact_mod_cast pRaw : (0:ℝ) ≤ c.posRaw) vP]
  refine ⟨paid,rem,shift,theta,?_⟩
  let offset := (s.defect-c.base)/c.move
  have inwardL : (c.lower.mean:ℝ)-(offset:ℝ) ≤ -g.left := by
    unfold negCentralInward at shift; linarith only [shift,dp,bounds.negMean]
  have inwardR : (c.upper.mean:ℝ)-(offset:ℝ) ≤ g.right := by
    unfold posCentralInward at shift; linarith only [shift,dn,bounds.posMean]
  have roundL := (Rat.cast_le (K:=ℝ)).mpr (HighFrequency.down_le (c.lower.mean-offset) (by decide : 0 < 10^8))
  have roundR := (Rat.cast_le (K:=ℝ)).mpr (HighFrequency.down_le (c.upper.mean-offset) (by decide : 0 < 10^8))
  have roundV := (Rat.cast_le (K:=ℝ)).mpr
    (HighFrequency.le_up ((s.defect-c.base)/c.cheapest) (by decide : 0 < 10^8))
  rw [Rat.cast_sub] at roundL roundR
  refine ⟨?_,?_,?_⟩
  · change ((max z.left _:ℚ):ℝ) ≤ _; rw [Rat.cast_max]; exact max_le prior.left (roundL.trans inwardL)
  · change ((max z.right _:ℚ):ℝ) ≤ _; rw [Rat.cast_max]; exact max_le prior.right (roundR.trans inwardR)
  · change _ ≤ ((min z.theta _:ℚ):ℝ); rw [Rat.cast_min]; exact le_min prior.variance (theta.trans roundV)

theorem RoundBounds.zero {s : StripData} {z : Geometry} {P : ProbabilityMeasure ℝ} {g : BoundedSupportGap P}
    (o : RoundBounds s z g) (law : StandardizedLaw P) (hz : s.defect-(s.prices z).base = 0) :
    negCondVariance P = 0 ∧ posCondVariance P = 0 := by
  have h := o.variance
  rw [hz,zero_div,Rat.cast_zero] at h
  have total := law.posCondVariance_add_negCondVariance
  obtain ⟨n,p⟩ := And.intro (negCondVariance_nonneg P) (posCondVariance_nonneg P)
  exact ⟨by linarith only [h,total,n,p],by linarith only [h,total,n,p]⟩

end Sharp.ClusterSide
