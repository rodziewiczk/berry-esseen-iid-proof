module

public import UniformTail.QuietScoreTransfer

/-! The integer displacement equals the raw threshold times the standard
deviation of a Bernoulli variable. Its absolute value is at most half the
threshold bound. From 329 onward, the positive slope on the other side
of the mean also fixes its sign. -/

@[expose] public section
open Real MeasureTheory Set BerryEsseen Sharp.FixedIndex
namespace Sharp.UniformTail

theorem jump_displacement_le {n k : ℕ} (hn : 0 < n) {p H : ℝ} (hp : p ∈ Ioo (0:ℝ) 1)
    (jump : H / Real.sqrt n = bernoulliSumAtom p n k) (threshold : |H| ≤ 63/50) :
    |(k:ℝ)-(n:ℝ)*p| ≤ 63/100 := by
  have variance : p*(1-p) ≤ (1/2)^2 := by nlinarith only [sq_nonneg (p-1/2)]
  have scale := (Real.sqrt_le_left (by norm_num : (0:ℝ) ≤ 1/2)).mpr variance
  rw [jump_displacement (p:=p) hn hp jump, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ (63/50:ℝ)*(1/2) := mul_le_mul threshold scale (Real.sqrt_nonneg _) (by norm_num)
    _ = _ := by norm_num

theorem quiet_floor_excluded_by_score {n : ℕ} (hn : 329 ≤ n) {P : ProbabilityMeasure ℝ} {H : ℝ}
    (f : FirstViolation n P H) (bad : esseenConstant < optimalConstant n)
    (quiet : lowerAmountAt n P + upperAmountAt n P ≤ 0)
    (prob : (P (Ioi 0):ℝ) ∈ Icc (382/1000:ℝ) (444/1000)) (threshold : |H| ≤ 63/50)
    (bound : ∀ k : ℕ, (n:ℝ)*(P (Ioi 0):ℝ) - k ∈ Icc 0 (63/100:ℝ) →
      binaryRightScore (P (Ioi 0):ℝ) n k ≤ esseenConstant) : False := by
  let p : ℝ := P (Ioi 0)
  obtain ⟨k,_,inside,jump,score,stationary⟩ := quiet_contact (by omega) f bad quiet
  have broad := jump_displacement_le (p:=p) (by omega) f.law.real_positive_weight_mem_Ioo jump threshold
  have high : (4097/10000:ℝ) ≤ optimalConstant n := by linarith only [esseen_enclosure.1,bad]
  have negative : (k:ℝ)-(n:ℝ)*p < 0 := by
    by_contra! h
    have slope := centralBinary_slope_pos_from_329 hn inside (p:=p)
      ⟨by linarith only [prob.1],by linarith only [prob.2]⟩ high
      ⟨h,by linarith only [(abs_le.mp broad).2]⟩
    exact (ne_of_gt slope) stationary
  have result := bound k (show (n:ℝ)*p-k ∈ Icc 0 (63/100:ℝ) from
    ⟨by linarith only [negative],by linarith only [(abs_le.mp broad).1]⟩)
  exact (not_lt_of_ge (score ▸ result)) bad

end Sharp.UniformTail
#print axioms Sharp.UniformTail.quiet_floor_excluded_by_score
