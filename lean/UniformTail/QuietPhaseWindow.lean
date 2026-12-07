module

public import UniformTail.StationaryPhase
public import UniformTail.JumpDisplacement
public import UniformTail.QuietContact
public import UniformTail.Predecessor

/-! Localize the jump of an exactly two-point optimizer. On the central
probability window the raw threshold first gives |k − np| ≤ 0.63. The
positive derivative excludes k ≥ np. The signed derivative estimate at
a stationary jump then gives the narrower negative displacement window. -/

@[expose] public section
open Real MeasureTheory Set BerryEsseen Sharp.FixedIndex
namespace Sharp.UniformTail

theorem quiet_phase_window {n : ℕ} (hn : 396 ≤ n) {P : ProbabilityMeasure ℝ} {H : ℝ}
    (f : FirstViolation n P H) (previous : optimalConstant (n-1) ≤ esseenConstant)
    (bad : esseenConstant < optimalConstant n) (quiet : lowerAmountAt n P + upperAmountAt n P ≤ 0)
    (prob : (P (Ioi 0):ℝ) ∈ Icc (384/1000:ℝ) (442/1000)) (threshold : |H| ≤ 63/50) :
    H * Real.sqrt ((P (Ioi 0):ℝ)*(1-(P (Ioi 0):ℝ))) ∈ Ioo (-445/1000:ℝ) (-238/1000) := by
  let p : ℝ := P (Ioi 0)
  have hp : p ∈ Ioo (0:ℝ) 1 := f.law.real_positive_weight_mem_Ioo
  obtain ⟨k,_,inside,jump,_,stationary⟩ := quiet_contact (by omega) f bad quiet
  have offset := jump_displacement (p:=p) (by omega) hp jump
  have variance : p*(1-p) ≤ (1/2)^2 := by nlinarith only [sq_nonneg (p-1/2)]
  have scale : Real.sqrt (p*(1-p)) ≤ 1/2 := (Real.sqrt_le_left (by norm_num)).mpr variance
  have broad : |(k:ℝ)-(n:ℝ)*p| ≤ 63/100 := by
    rw [offset,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _ ≤ (63/50:ℝ)*(1/2) := mul_le_mul threshold scale (Real.sqrt_nonneg _) (by norm_num)
      _ = _ := by norm_num
  have lower : (4097/10000:ℝ) ≤ optimalConstant n := by linarith only [esseen_enclosure.1,bad]
  have negative : (k:ℝ)-(n:ℝ)*p < 0 := by
    by_contra! h
    have slope := centralBinary_slope_pos_from_329 (by omega) inside (p:=p)
      ⟨by linarith only [prob.1],by linarith only [prob.2]⟩ lower
      ⟨h,by linarith only [(abs_le.mp broad).2]⟩
    exact (ne_of_gt slope) stationary
  have top := smoothing_upper (N:=396) (by decide) hn (by decide +kernel) previous
  have cap : smoothingUpper 396 ≤ 167/400 := by decide +kernel
  have capReal : (smoothingUpper 396:ℝ) ≤ 167/400 := by
    simpa only [Rat.cast_div,Rat.cast_ofNat] using ((Rat.cast_le (K:=ℝ)).mpr cap)
  have narrow := Stationary.finiteBinomial_stationary_phase_from_396 hn inside (p:=p) prob
    ⟨by linarith only [negative],by linarith only [(abs_le.mp broad).1]⟩ ⟨lower,top.trans capReal⟩ stationary
  change H * Real.sqrt (p*(1-p)) ∈ _
  rw [← offset]
  exact ⟨by linarith only [narrow.2],by linarith only [narrow.1]⟩

end Sharp.UniformTail
#print axioms Sharp.UniformTail.quiet_phase_window
