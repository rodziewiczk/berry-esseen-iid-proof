module

public import Sharp.FixedIndexContact
public import Sharp.ConservationCore
public import Sharp.EsseenConstant
public import BerryEsseen.Probability.OptimizerConservation

/-! Apply the conservation balance to the optimizer that attains the score
at the original raw threshold, for any positive number of summands. -/

@[expose] public section
noncomputable section
open BerryEsseen MeasureTheory ProbabilityTheory
namespace Sharp.FixedIndex

theorem density_at_zero : (997/2500:ℝ) ≤ gaussianPDFReal 0 1 0 ∧
    gaussianPDFReal 0 1 0 ≤ 2/5 := by
  have val : gaussianPDFReal 0 1 0 = 1/Real.sqrt (2*Real.pi) := by simp [gaussianPDFReal,one_div]
  rw [val]
  have den : 0 < Real.sqrt (2*Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have sq := Real.sq_sqrt (by positivity : 0 ≤ 2*Real.pi)
  constructor
  · apply (le_div_iff₀ den).mpr
    nlinarith only [sq,Real.pi_lt_d20,sq_nonneg (Real.sqrt (2*Real.pi)-2500/997)]
  · apply (div_le_iff₀ den).mpr
    have lower : (5/2:ℝ) ≤ Real.sqrt (2*Real.pi) :=
      (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith only [Real.pi_gt_d20])
    linarith only [lower]

theorem FirstViolation.conservation {n : ℕ} (hn : 0 < n) {P : ProbabilityMeasure ℝ} {H : ℝ}
    (f : FirstViolation n P H) (bad : esseenConstant < optimalConstant n) :
    ConservationBudget.BalanceAt n (optimalConstant n) esseenConstant (thirdAbsoluteMoment P)
      (gaussianPDFReal 0 1 0) (supportGapDefect P) H (conservationRemainder P n H (optimalConstant n))
      (n*Real.sqrt n*contactGapL P n H) :=
  ⟨conservation_positive_identity_of_attains f.law n hn H f.attains, bad.le,
    by linarith only [esseen_enclosure.1], f.law.thirdAbsoluteMoment_pos.le, density_at_zero,
    f.law.supportGapDefect_nonneg, by positivity [f.law.contactGapL_nonneg n H],
    Nat.cast_pos.mpr hn⟩

end Sharp.FixedIndex
