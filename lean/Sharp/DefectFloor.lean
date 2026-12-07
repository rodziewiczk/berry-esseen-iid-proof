module

public import Sharp.SeedFeasibility

/-! Lower bound for the part of the gap defect that a starting moment
box must already pay. All endpoints here are the exact rational
expressions used at the start of `seed.project`. -/

@[expose] public section
open BerryEsseen MeasureTheory Set
namespace Sharp

def sigmaLower : ℚ := 3162277660/1000000000

def MomentCell.gapBase (c : MomentCell) : ℚ :=
  max (sigmaLower*c.rho.lo-c.gamma.hi)
    ((sigmaLower-1)*c.positive.third.lo+(sigmaLower+1)*c.negative.third.lo)

def MomentCell.compulsory (c : MomentCell) : ℚ :=
  let m := c.meanBand.hi
  let v := c.massBand.bernoulliVariance.lo
  max 0 (c.gapBase-6*m*min 1 (m^2/v))

theorem MomentCell.gapBase_sound {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    {c : MomentCell} (h : c.Contains P) :
    (c.gapBase:ℝ) ≤ Real.sqrt 10*thirdAbsoluteMoment P-thirdSignedMoment P := by
  have root : (sigmaLower:ℝ) ≤ Real.sqrt 10 := by
    norm_num [sigmaLower]
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 10),Real.sqrt_nonneg 10]
  have scale := mul_le_mul_of_nonneg_right root law.thirdAbsoluteMoment_pos.le
  obtain ⟨pos,neg⟩ := c.signs_sound law h
  have mixed : (sigmaLower:ℝ)*thirdAbsoluteMoment P-thirdSignedMoment P =
      (sigmaLower-1:ℝ)*posThirdMoment P+(sigmaLower+1:ℝ)*negThirdMoment P := by
    rw [← posThirdMoment_add_negThirdMoment law,← posThirdMoment_sub_negThirdMoment law]
    ring
  unfold gapBase
  push_cast
  apply max_le
  · linarith only [scale,h.2.2.2,mul_le_mul_of_nonneg_left h.1.1
      (by norm_num [sigmaLower] : (0:ℝ) ≤ sigmaLower)]
  · linarith only [scale,mixed,mul_le_mul_of_nonneg_left pos.2.1
      (by norm_num [sigmaLower] : (0:ℝ) ≤ sigmaLower-1),mul_le_mul_of_nonneg_left neg.2.1
      (by norm_num [sigmaLower] : (0:ℝ) ≤ sigmaLower+1)]

theorem MomentCell.positive_divisors {c : MomentCell} {P : ProbabilityMeasure ℝ}
    (law : StandardizedLaw P) (h : c.Contains P) :
    0 < c.meanFloor ∧ 0 < c.massBand.lo ∧ c.massBand.hi < 1 := by
  obtain ⟨pos,neg⟩ := c.signs_sound law h
  have r : 0 < c.rho.hi := by exact_mod_cast law.thirdAbsoluteMoment_pos.trans_le h.1.2
  have m : 0 < c.meanFloor := by
    apply lt_of_lt_of_le _ (le_max_left _ _)
    positivity
  have a : 0 < c.positive.second.hi := by exact_mod_cast law.pos_and_neg_secondMoment_pos.1.trans_le pos.1.2
  have b : 0 < c.negative.second.hi := by exact_mod_cast law.pos_and_neg_secondMoment_pos.2.trans_le neg.1.2
  exact ⟨m, div_pos (sq_pos_of_pos m) a, sub_lt_self _ (div_pos (sq_pos_of_pos m) b)⟩

theorem MomentCell.varianceFloor_pos {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    {c : MomentCell} (h : c.Contains P) : 0 < c.massBand.bernoulliVariance.lo := by
  obtain ⟨_,low,high⟩ := c.positive_divisors law h
  have mass := c.mass_sound law h
  have order : c.massBand.lo ≤ c.massBand.hi := (Rat.cast_le (K:=ℝ)).mp (mass.1.trans mass.2)
  exact lt_min (mul_pos low (sub_pos.mpr (order.trans_lt high)))
    (mul_pos (low.trans_le order) (sub_pos.mpr high))

/-- Convert the geometric defect inequality for the actual sign mass and
mean into the rational lower bound. Positivity of the variance divisor
follows from the seed itself. -/
theorem MomentCell.compulsory_sound {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    {c : MomentCell} (h : c.Contains P) {D : ℝ} (nonneg : 0 ≤ D)
    (debt : let p := (P:Measure ℝ).real (Ioi 0)
            let m := halfAbsMean P
            Real.sqrt 10*thirdAbsoluteMoment P-thirdSignedMoment P-
              6*m*min 1 (m^2/(p*(1-p))) ≤ D) : (c.compulsory:ℝ) ≤ D := by
  let p := (P:Measure ℝ).real (Ioi 0)
  have variance := RationalRange.bernoulli_sound (c.mass_sound law h)
  have var₀ : (0:ℝ) < c.massBand.bernoulliVariance.lo := by exact_mod_cast c.varianceFloor_pos law h
  have v₀ : 0 < p*(1-p) := var₀.trans_le variance.1
  have hm := (c.mean_sound law h).2
  have m₀ := law.halfAbsMean_pos.le
  have ratio : (halfAbsMean P)^2/(p*(1-p)) ≤ (c.meanBand.hi:ℝ)^2/c.massBand.bernoulliVariance.lo :=
    div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ m₀ hm 2) var₀ variance.1
  have prod := mul_le_mul hm (min_le_min_left 1 ratio)
    (le_min (by norm_num) (div_nonneg (sq_nonneg _) v₀.le)) (m₀.trans hm)
  change _-6*halfAbsMean P*min 1 (halfAbsMean P^2/(p*(1-p))) ≤ D at debt
  unfold compulsory
  push_cast
  exact max_le nonneg (by linarith only [c.gapBase_sound law h,prod,debt])

end Sharp
