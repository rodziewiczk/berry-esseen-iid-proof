module

public import UniformTail.FiniteMomentSupport
public import BerryEsseen.Certificates.Data.PrawitzN20Checks11
public import BerryEsseen.Certificates.Data.SupportTailN20To24Checks
public import BerryEsseen.Certificates.Data.SupportTailN25To31Checks
public import BerryEsseen.Certificates.Data.SupportTailN32To39Checks

/-! Between 20 and 39 summands the same nine unrestricted Fourier strips
cover all third moments from 3/2 to 19/10. Above 19/10, the support radius
and Cantelli cut the half-line into three pre-existing quadrature batches. -/

@[expose] public section
open Real MeasureTheory BerryEsseen Sharp.FixedIndex
namespace Sharp.UniformTail

private def middle : PrawitzCoverSpec where
  ns := [20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39]
  rhoStart := ⟨291,200⟩
  rhoEnd := ⟨19,10⟩
  target := prawitzFourierTarget
  eps := prawitzDefaultEps
  strips := [
    prawitzN20Strip22,prawitzN20Strip23,prawitzN20Strip24,prawitzN20Strip25,prawitzN20Strip26,
    prawitzN20Strip27,prawitzN20Strip28,prawitzN20Strip29,prawitzN20Strip30]

private theorem middle_checked : checkCoverSpec middle = true := by
  apply checkCoverSpec_of_strips (by prawitz_kernel_rfl)
  apply List.all_eq_true.mp
  simp only [middle,List.all_cons,List.all_nil,Bool.true_and,
    prawitzN20Strip22_20To39_ok,prawitzN20Strip23_20To39_ok,prawitzN20Strip24_20To39_ok,
    prawitzN20Strip25_20To39_ok,prawitzN20Strip26_20To39_ok,prawitzN20Strip27_20To39_ok,
    prawitzN20Strip28_20To39_ok,prawitzN20Strip29_20To39_ok,prawitzN20Strip30_20To39_ok]

theorem finite_moment_lt {n : ℕ} (hn : 20 ≤ n) (hu : n ≤ 39)
    {P : ProbabilityMeasure ℝ} {H : ℝ} (f : FirstViolation n P H)
    (bad : esseenConstant < optimalConstant n) : thirdAbsoluteMoment P < 3/2 := by
  by_contra! lower
  by_cases near : thirdAbsoluteMoment P ≤ 19/10
  · have member : n ∈ middle.ns := by
      change n ∈ [20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39]
      simp only [List.mem_cons,List.not_mem_nil]; omega
    have q := f.law.normalizedScore_lt_of_checkCoverSpec middle_checked member
      (show thirdAbsoluteMoment P ∈ Set.Icc (291/200 : ℝ) (19/10) from ⟨by linarith only [lower],near⟩)
    change normalizedScore P n < 4097/10000 at q
    linarith only [bad,esseen_enclosure.1,f.score_le_normalized (by omega),q]
  have start : (19/10:ℝ) ≤ thirdAbsoluteMoment P := le_of_not_ge near
  by_cases first : n ≤ 24
  · apply finite_support_exclusion (by omega) first f bad supTailN20To24Cover supTailN20To24Cover_ok
      (root:=49/10)
    · change n ∈ [20,21,22,23,24]; simp only [List.mem_cons,List.not_mem_nil]; omega
    · decide +kernel
    · rfl
    · exact start
    · norm_num
    · norm_num
    · change (271/500:ℝ)*(49/10) ≤ (40972/100000)*(13/2); norm_num
  by_cases second : n ≤ 31
  · apply finite_support_exclusion (by omega) second f bad supTailN25To31Cover supTailN25To31Cover_ok
      (root:=557/100)
    · change n ∈ [25,26,27,28,29,30,31]; simp only [List.mem_cons,List.not_mem_nil]; omega
    · decide +kernel
    · rfl
    · exact start
    · norm_num
    · norm_num
    · change (271/500:ℝ)*(557/100) ≤ (40972/100000)*(37/5); norm_num
  · apply finite_support_exclusion (by omega) hu f bad supTailN32To39Cover supTailN32To39Cover_ok
      (root:=25/4)
    · change n ∈ [32,33,34,35,36,37,38,39]; simp only [List.mem_cons,List.not_mem_nil]; omega
    · decide +kernel
    · rfl
    · exact start
    · norm_num
    · norm_num
    · change (271/500:ℝ)*(25/4) ≤ (40972/100000)*(83/10); norm_num

end Sharp.UniformTail
#print axioms Sharp.UniformTail.finite_moment_lt
