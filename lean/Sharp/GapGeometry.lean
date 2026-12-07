module

public import Sharp.InnerGap
public import Mathlib.MeasureTheory.Measure.Support

/-! Geometry used on a seed once both inward radii are positive.
The conditional mean on each side bounds its near endpoint. An
additional probability cut improves the positive endpoint once more. -/

@[expose] public section
open BerryEsseen MeasureTheory Set
namespace Sharp

def InnerGap.massRange (g : InnerGap) (meanHi : ℚ) (p : RationalRange) : RationalRange :=
  ⟨max p.lo (1-meanHi/g.left), min p.hi (meanHi/g.right)⟩

def MomentCell.leftTop (c : MomentCell) (radius : ℚ) : ℚ :=
  min radius (min (c.negative.second.hi/c.meanFloor) (c.meanBand.hi/(1-c.massBand.hi)))

def MomentCell.rightTop (c : MomentCell) (radius : ℚ) (g : InnerGap) : ℚ :=
  min (min radius (min (c.positive.second.hi/c.meanFloor) (c.meanBand.hi/c.massBand.lo)))
    (c.meanBand.hi/(g.massRange c.meanBand.hi c.massBand).lo)

theorem SignRadii.on_support {P : ProbabilityMeasure ℝ} {L R : ℚ} (rad : SignRadii P L R) :
    (P:Measure ℝ).support ⊆ Icc (-(L:ℝ)) (R:ℝ) := by
  apply Measure.support_subset_of_isClosed isClosed_Icc
  have l := (Rat.cast_nonneg (K:=ℝ)).mpr rad.left_nonneg
  have r := (Rat.cast_nonneg (K:=ℝ)).mpr rad.right_nonneg
  filter_upwards [rad.negative,rad.positive] with t neg pos
  rcases lt_trichotomy t 0 with tn | rfl | tp
  · exact ⟨(abs_le.mp (neg tn)).1,tn.le.trans r⟩
  · exact ⟨neg_nonpos.mpr l,r⟩
  · exact ⟨(neg_nonpos.mpr l).trans tp.le,(abs_le.mp (pos tp)).2⟩

theorem MomentCell.gap_geometry {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    {c : MomentCell} (h : c.Contains P) {L R : ℚ} {g : InnerGap} {A B : ℝ}
    (left : 0 < g.left) (right : 0 < g.right) (a : (g.left:ℝ) ≤ A) (b : (g.right:ℝ) ≤ B)
    (support : A ≤ (L:ℝ) ∧ B ≤ (R:ℝ))
    (means : let p := (P:Measure ℝ).real (Ioi 0)
             p*B ≤ halfAbsMean P ∧ (1-p)*A ≤ halfAbsMean P)
    (seconds : A ≤ negSecondMoment P/halfAbsMean P ∧ B ≤ posSecondMoment P/halfAbsMean P) :
    let p := (P:Measure ℝ).real (Ioi 0)
    (g.massRange c.meanBand.hi c.massBand).Contains p ∧
      A ≤ (c.leftTop L:ℝ) ∧ B ≤ (c.rightTop R g:ℝ) := by
  let p := (P:Measure ℝ).real (Ioi 0)
  have mass := c.mass_sound law h
  have mean := c.mean_sound law h
  obtain ⟨plus,minus⟩ := c.signs_sound law h
  obtain ⟨m₀,p₀,q₀⟩ := c.positive_divisors law h
  have m' : (0:ℝ) < c.meanFloor := by exact_mod_cast m₀
  have p' : (0:ℝ) < c.massBand.lo := by exact_mod_cast p₀
  have q' : (0:ℝ) < 1-c.massBand.hi := sub_pos.mpr (by exact_mod_cast q₀)
  have pl : 0 ≤ p := p'.le.trans mass.1
  have ql : 0 ≤ 1-p := by linarith only [q',mass.2]
  have l : (0:ℝ) < g.left := by exact_mod_cast left
  have r : (0:ℝ) < g.right := by exact_mod_cast right
  have pA := (mul_le_mul_of_nonneg_left a ql).trans (means.2.trans mean.2)
  have pB := (mul_le_mul_of_nonneg_left b pl).trans (means.1.trans mean.2)
  have narrowed : (g.massRange c.meanBand.hi c.massBand).Contains p := by
    unfold InnerGap.massRange RationalRange.Contains
    push_cast
    exact ⟨max_le mass.1 (by linarith only [(le_div_iff₀ l).mpr pA]),
      le_min mass.2 ((le_div_iff₀ r).mpr pB)⟩
  have n₀ : (0:ℝ) < (g.massRange c.meanBand.hi c.massBand).lo := by
    change (0:ℝ) < ((max _ _:ℚ):ℝ)
    rw [Rat.cast_max]
    exact p'.trans_le (le_max_left _ _)
  refine ⟨narrowed,?_,?_⟩
  · unfold leftTop
    push_cast
    refine le_min support.1 (le_min ?_ ((le_div_iff₀ q').mpr ?_))
    · exact seconds.1.trans (div_le_div₀ (law.pos_and_neg_secondMoment_pos.2.le.trans minus.1.2) minus.1.2 m' mean.1)
    · nlinarith only [means.2,mean.2,mul_le_mul_of_nonneg_right mass.2 (l.le.trans a)]
  · unfold rightTop
    push_cast
    refine le_min (le_min support.2 (le_min ?_ ((le_div_iff₀ p').mpr ?_))) ((le_div_iff₀ n₀).mpr ?_)
    · exact seconds.2.trans (div_le_div₀ (law.pos_and_neg_secondMoment_pos.1.le.trans plus.1.2) plus.1.2 m' mean.1)
    · nlinarith only [means.1,mean.2,mul_le_mul_of_nonneg_right mass.1 (r.le.trans b)]
    · nlinarith only [means.1,mean.2,mul_le_mul_of_nonneg_right narrowed.1 (r.le.trans b)]

end Sharp
