module

public import integration.FixedIndexWindow

/-! Within a probability strip a list of projected rows is replaced by
coordinatewise enclosures. Correlations can be forgotten here because every
bound below must hold on each contributing row separately. -/

@[expose] public section
open BerryEsseen MeasureTheory Set Sharp.ConservationBudget
namespace Sharp.Fifteen

open Sharp.FixedIndex

structure StripHull where
  moments : MomentCell
  mean : RationalRange
  fourth : ℚ
  linear : RationalRange
  gap : InnerGap
  theta : ℚ
  bounds : Bounds

def rangeEncloses (wide narrow : RationalRange) : Bool :=
  decide (wide.lo ≤ narrow.lo ∧ narrow.hi ≤ wide.hi)

theorem rangeEncloses_sound {a b : RationalRange} (check : rangeEncloses a b)
    {x : ℝ} (h : b.Contains x) : a.Contains x := by
  obtain ⟨left,right⟩ := of_decide_eq_true check
  exact ⟨((Rat.cast_le (K:=ℝ)).mpr left).trans h.1,h.2.trans ((Rat.cast_le (K:=ℝ)).mpr right)⟩

def StripHull.encloses (s : StripHull) (strip : RationalRange) (a : ProjectedCell) : Bool :=
  rangeEncloses s.moments.rho a.moments.rho &&
  rangeEncloses s.moments.beta a.moments.beta &&
  rangeEncloses s.moments.gamma a.moments.gamma &&
  rangeEncloses s.mean a.moments.meanBand &&
  rangeEncloses s.linear (a.moments.linearBand a.left a.right) &&
  decide (a.moments.fourthCeiling a.left a.right ≤ s.fourth ∧
    0 < s.gap.left ∧ s.gap.left ≤ a.row.gap.left ∧ 0 < s.gap.right ∧ s.gap.right ≤ a.row.gap.right ∧
    a.varianceCap strip ≤ s.theta ∧ a.row.bounds.defect ≤ s.bounds.defect ∧
    a.row.bounds.minus ≤ s.bounds.minus ∧ a.row.bounds.plus ≤ s.bounds.plus)

structure StripHull.Contains (s : StripHull) (P : ProbabilityMeasure ℝ) (H : ℝ) : Prop where
  moments : s.moments.Contains P
  mean : s.mean.Contains (halfAbsMean P)
  fourth : fourthMoment P ≤ (s.fourth:ℝ)
  linear : s.linear.Contains (k1Moment P)
  positive : 0 < s.gap.left ∧ 0 < s.gap.right
  outside : ∀ᵐ x ∂(P:Measure ℝ), x ≤ -(s.gap.left:ℝ) ∨ (s.gap.right:ℝ) ≤ x
  theta : totalCondVariance P ≤ (s.theta:ℝ)
  budget : s.bounds.Contains (supportGapDefect P) H

theorem StripHull.sound {s : StripHull} {a : ProjectedCell} {P : ProbabilityMeasure ℝ} {H : ℝ}
    (law : StandardizedLaw P) (physical : a.Contains P H) {strip : RationalRange}
    (mass : strip.Contains ((P:Measure ℝ).real (Ioi 0))) (checked : s.encloses strip a) :
    s.Contains P H := by
  simp only [encloses,Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨⟨⟨⟨⟨rho,beta⟩,gamma⟩,mean⟩,linear⟩,fourth,lpos,left,rpos,right,theta,d,m,p⟩ := checked
  have cell := physical.1
  have start := cell.firstMoments.moments
  have row := physical.2
  refine ⟨⟨rangeEncloses_sound rho start.1,rangeEncloses_sound beta start.2.1,
    rangeEncloses_sound gamma start.2.2⟩,rangeEncloses_sound mean cell.firstMoments.mean,
    cell.fourth.trans ((Rat.cast_le (K:=ℝ)).mpr fourth),rangeEncloses_sound linear cell.coefficient,
    ⟨lpos,rpos⟩,?_,(a.strip_sound law physical mass).2.trans ((Rat.cast_le (K:=ℝ)).mpr theta),?_⟩
  · filter_upwards [row.support] with x hx
    exact hx.imp (fun h => h.trans (neg_le_neg ((Rat.cast_le (K:=ℝ)).mpr left)))
      (fun h => ((Rat.cast_le (K:=ℝ)).mpr right).trans h)
  · exact ⟨row.budget.1.trans ((Rat.cast_le (K:=ℝ)).mpr d),
      (neg_le_neg ((Rat.cast_le (K:=ℝ)).mpr m)).trans row.budget.2.1,
      row.budget.2.2.trans ((Rat.cast_le (K:=ℝ)).mpr p)⟩

/-- Every retained inner interval lies inside the central gap of the actual
law. Its endpoints can therefore be used in the two variance prices. -/
theorem StripHull.Contains.central_gap {s : StripHull} {P : ProbabilityMeasure ℝ} {H : ℝ}
    (h : s.Contains P H) (law : StandardizedLaw P) :
    ∃ g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right ∧
      (s.gap.left:ℝ) ≤ -g.left ∧ (s.gap.right:ℝ) ≤ g.right := by
  have supp : (P:Measure ℝ).support ⊆ Iic (-(s.gap.left:ℝ)) ∪ Ici (s.gap.right:ℝ) :=
    Measure.support_subset_of_isClosed (isClosed_Iic.union isClosed_Ici) h.outside
  have lpos : (0:ℝ) < s.gap.left := by exact_mod_cast h.positive.1
  have rpos : (0:ℝ) < s.gap.right := by exact_mod_cast h.positive.2
  have zero : (0:ℝ) ∉ (P:Measure ℝ).support := by
    intro hz
    rcases supp hz with hl | hr
    · exact (not_le.mpr (neg_lt_zero.mpr lpos)) hl
    · exact (not_le.mpr rpos) hr
  obtain ⟨g, ⟨hl, hr⟩, _⟩ := law.existsUnique_boundedSupportGap_at_zero zero
  have left := (supp g.left_mem).resolve_right (not_le.mpr (hl.trans rpos))
  have right := (supp g.right_mem).resolve_left (not_le.mpr ((neg_lt_zero.mpr lpos).trans hr))
  have hlower : g.left ≤ -(s.gap.left:ℝ) := left
  exact ⟨g, hl, hr, by simpa only [neg_neg] using neg_le_neg hlower, right⟩

end Sharp.Fifteen
