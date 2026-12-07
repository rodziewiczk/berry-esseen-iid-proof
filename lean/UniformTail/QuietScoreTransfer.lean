module

public import UniformTail.QuietPhaseWindow

/-! At the Bernoulli contact, the sole remaining scalar inequality is the
bound on the binomial score in the stationary displacement interval. -/

@[expose] public section
open Real MeasureTheory Set BerryEsseen Sharp.FixedIndex
namespace Sharp.UniformTail

theorem quiet_excluded_by_score {n : ℕ} (hn : 396 ≤ n) {P : ProbabilityMeasure ℝ} {H : ℝ}
    (f : FirstViolation n P H) (previous : optimalConstant (n-1) ≤ esseenConstant)
    (bad : esseenConstant < optimalConstant n) (quiet : lowerAmountAt n P + upperAmountAt n P ≤ 0)
    (prob : (P (Ioi 0):ℝ) ∈ Icc (384/1000:ℝ) (442/1000)) (threshold : |H| ≤ 63/50)
    (bound : ∀ k : ℕ, (k:ℝ) - (n:ℝ)*(P (Ioi 0):ℝ) ∈ Icc (-445/1000:ℝ) (-238/1000) →
      binaryRightScore (P (Ioi 0):ℝ) n k ≤ esseenConstant) : False := by
  have narrow := quiet_phase_window hn f previous bad quiet prob threshold
  obtain ⟨k,_,_,jump,score,_⟩ := quiet_contact (by omega) f bad quiet
  have offset := jump_displacement (p:=(P (Ioi 0):ℝ)) (by omega) f.law.real_positive_weight_mem_Ioo jump
  have result := bound k (by rw [offset]; exact ⟨narrow.1.le,narrow.2.le⟩)
  exact (not_lt_of_ge (score ▸ result)) bad

end Sharp.UniformTail
#print axioms Sharp.UniformTail.quiet_excluded_by_score
