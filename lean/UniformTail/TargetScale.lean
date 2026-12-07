module

public import UniformTail.PhysicalVariances
public import UniformTail.Predecessor

/-! Scale the smoothing upper bound and the lower bound on the extremal
score by the possible physical variances in a probability strip. -/

@[expose] public section
open Real Set MeasureTheory BerryEsseen Sharp.IidCounts
namespace Sharp.UniformTail

def targetScale (N : ℕ) (d : CountDomain) : RationalRange :=
  let v := varianceFloor d
  let w := varianceCeiling N d
  ⟨(4095/10000)/(w*RationalRoot.upper w),smoothingUpper N/(v*RationalRoot.lower v)⟩

theorem targetScale_sound {N n : ℕ} (hN : 2 ≤ N) (hn : N ≤ n)
    (previous : optimalConstant (n-1) ≤ esseenConstant)
    (rootPositive : 0 < RationalRoot.lower ((N:ℚ)-1))
    {d : CountDomain} {P : ProbabilityMeasure ℝ} {H : ℝ} (law : StandardizedLaw P)
    (box : d.Realizes n P H) (low : esseenConstant ≤ optimalConstant n)
    (vpos : 0 < varianceFloor d) (rpos : 0 < RationalRoot.lower (varianceFloor d)) :
    (targetScale N d).Contains (optimalConstant n/(Real.sqrt (totalVariance P))^3) := by
  let v := varianceFloor d
  let w := varianceCeiling N d
  obtain ⟨_,_,_,vl,vw,cap,_⟩ := physical_variances (by omega : 0 < N) hn law box
  have tlo := vl.trans vw
  have vp : (0:ℝ) < v := (Rat.cast_pos (K:=ℝ)).mpr vpos
  have rp : (0:ℝ) < RationalRoot.lower v := (Rat.cast_pos (K:=ℝ)).mpr rpos
  have tp := vp.trans_le tlo
  have wp := tp.trans_le cap
  have wq : 0 ≤ w := by exact_mod_cast wp.le
  have lo := (RationalRoot.real_bounds vpos.le).1.trans (Real.sqrt_le_sqrt tlo)
  have hi := (Real.sqrt_le_sqrt cap).trans (RationalRoot.real_bounds wq).2
  have denLo := mul_le_mul tlo lo rp.le tp.le
  have denHi := mul_le_mul cap hi (Real.sqrt_nonneg _) wp.le
  have up := smoothing_upper hN hn rootPositive previous
  have bot : (4095/10000:ℝ) ≤ optimalConstant n := (by norm_num : (4095/10000:ℝ) ≤ 40972/100000).trans (esseen_enclosure.1.trans low)
  have nonneg := (by norm_num : (0:ℝ) ≤ 4095/10000).trans bot
  change (((4095/10000)/(w*RationalRoot.upper w):ℚ):ℝ) ≤ _ ∧ _ ≤ ((smoothingUpper N/(v*RationalRoot.lower v):ℚ):ℝ)
  push_cast
  rw [pow_succ,Real.sq_sqrt tp.le]
  exact ⟨div_le_div₀ nonneg bot (mul_pos tp (Real.sqrt_pos.mpr tp)) denHi,
    div_le_div₀ (nonneg.trans up) up (mul_pos vp rp) denLo⟩

end Sharp.UniformTail
#print axioms Sharp.UniformTail.targetScale_sound
