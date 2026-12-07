module

public import integration.FixedIndexProjection
public import BerryEsseen.Probability.ConditionalVarianceFeasibility

/-! Project retained moment boxes onto 840 closed probability intervals.
On their intersection, the same between-cluster variance identity justifies
both the feasibility filter and the upper bound on the within-cluster variance. -/

@[expose] public section
open BerryEsseen MeasureTheory Set
namespace Sharp.FixedIndex

structure ProjectedCell where
  moments : MomentCell
  left : ℚ
  right : ℚ
  row : ProjectedRow

def ProjectedCell.Contains (a : ProjectedCell) (P : ProbabilityMeasure ℝ) (H : ℝ) : Prop :=
  SeedProjection a.moments P a.left a.right ∧ a.row.Contains P H

def probabilityStrip (i : Fin 840) : RationalRange := ⟨(i.val:ℚ)/840,((i.val:ℚ)+1)/840⟩

set_option maxRecDepth 8192 in
private theorem strip_cover : coversRange probabilityStrip 0 1 (List.finRange 840) := by decide +kernel

def commonMass (a b : RationalRange) : RationalRange := ⟨max a.lo b.lo,min a.hi b.hi⟩

theorem commonMass_contains {a b : RationalRange} {p : ℝ} (ha : a.Contains p) (hb : b.Contains p) :
    (commonMass a b).Contains p := by
  change ((max a.lo b.lo:ℚ):ℝ) ≤ p ∧ p ≤ ((min a.hi b.hi:ℚ):ℝ)
  rw [Rat.cast_max,Rat.cast_min]
  exact ⟨max_le ha.1 hb.1,le_min ha.2 hb.2⟩

def ProjectedCell.meets (a : ProjectedCell) (strip : RationalRange) : Bool :=
  let common := commonMass a.row.mass strip
  decide (common.lo ≤ common.hi ∧ a.moments.meanFloor^2 ≤ common.bernoulliVariance.hi)

/-- This is the upper bound on θ used by the original hull of all rows in
a strip. Replacing the variance on the intersection by its upper bound on
the whole strip can only enlarge the bound. -/
def ProjectedCell.varianceCap (a : ProjectedCell) (strip : RationalRange) : ℚ :=
  1-a.moments.meanFloor^2/strip.bernoulliVariance.hi

theorem ProjectedCell.strip_sound {P : ProbabilityMeasure ℝ} {H : ℝ} (law : StandardizedLaw P)
    {a : ProjectedCell} (h : a.Contains P H) {strip : RationalRange}
    (hs : strip.Contains ((P:Measure ℝ).real (Ioi 0))) :
    a.meets strip ∧ totalCondVariance P ≤ (a.varianceCap strip:ℝ) := by
  let p := (P:Measure ℝ).real (Ioi 0)
  let v := p*(1-p)
  have hp := law.real_positive_weight_mem_Ioo
  have vpos : 0 < v := mul_pos hp.1 (sub_pos.mpr hp.2)
  have identity : 1-totalCondVariance P = halfAbsMean P^2/v := by
    simpa only [probMeasure_coe_eq_measureReal,p,v] using law.one_sub_totalCondVariance_eq_halfAbsMean_sq_div
  have mass := commonMass_contains h.2.mass hs
  have var := RationalRange.bernoulli_sound mass
  have vs := RationalRange.bernoulli_sound hs
  have lo : 0 ≤ a.moments.meanFloor := by
    apply le_trans _ (le_max_left _ _)
    have hi : 0 < a.moments.rho.hi := by exact_mod_cast law.thirdAbsoluteMoment_pos.trans_le h.1.firstMoments.moments.1.2
    positivity
  have meanSq := pow_le_pow_left₀ ((Rat.cast_nonneg (K:=ℝ)).mpr lo) h.1.firstMoments.mean.1 2
  have mBound : halfAbsMean P^2 ≤ v := by
    have small : halfAbsMean P^2/v ≤ 1 := by linarith only [identity,totalCondVariance_nonneg P]
    simpa using (div_le_iff₀ vpos).mp small
  constructor
  · apply decide_eq_true
    exact ⟨by exact_mod_cast mass.1.trans mass.2,by exact_mod_cast meanSq.trans (mBound.trans var.2)⟩
  · have frac := div_le_div₀ (sq_nonneg _) meanSq vpos vs.2
    unfold varianceCap
    push_cast
    linarith only [frac,identity]

theorem strip_placement (rows : List ProjectedCell) {P : ProbabilityMeasure ℝ} {H : ℝ}
    (law : StandardizedLaw P) {a : ProjectedCell} (member : a ∈ rows) (h : a.Contains P H) :
    ∃ i : Fin 840, (probabilityStrip i).Contains ((P:Measure ℝ).real (Ioi 0)) ∧
      a ∈ rows.filter (fun row => row.meets (probabilityStrip i)) ∧
      totalCondVariance P ≤ (a.varianceCap (probabilityStrip i):ℝ) := by
  obtain ⟨i,_,hs⟩ := coversRange_sound _ strip_cover (v := (P:Measure ℝ).real (Ioi 0))
    (by simpa only [Rat.cast_zero,Rat.cast_one,mem_Icc] using And.intro measureReal_nonneg measureReal_le_one)
  have result := a.strip_sound law h hs
  exact ⟨i,hs,List.mem_filter.mpr ⟨member,result.1⟩,result.2⟩

end Sharp.FixedIndex
