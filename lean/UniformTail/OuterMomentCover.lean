module

public import UniformTail.OuterMoment
public import Sharp.MomentCover

/-! The three levels cover the absolute third moment, signed second
moment and skewness, in that order. Every endpoint is included. Each
leaf has a kernel-checked bound against its own compulsory defect. -/

@[expose] public section
open Real MeasureTheory BerryEsseen Sharp.ConservationBudget Sharp.FixedIndex
namespace Sharp.UniformTail.OuterMoment

structure SkewCase (rho beta : RationalRange) where
  gamma : RationalRange
  witness : Witness
  checked : witness.check ⟨rho,beta,gamma⟩

structure SignCases (rho : RationalRange) where
  band : SignedBand
  cases : List (SkewCase rho band.beta)
  cover : coversRange SkewCase.gamma band.gamma.lo band.gamma.hi cases

structure MomentCases where
  rho : RationalRange
  betaRadius : ℚ
  signs : List (SignCases rho)
  feasible : (MomentBand.mk rho betaRadius (signs.map SignCases.band)).check

theorem MomentCases.excludes (b : MomentCases) {n : ℕ} (hn : 40 ≤ n)
    {P : ProbabilityMeasure ℝ} {H : ℝ} (f : FirstViolation n P H)
    (previous : optimalConstant (n-1) ≤ esseenConstant) (bad : esseenConstant < optimalConstant n)
    (rho : b.rho.Contains (thirdAbsoluteMoment P)) : False := by
  obtain ⟨s,member,beta,gamma⟩ := MomentBand.sound b.feasible f.law rho
  obtain ⟨sg,_,rfl⟩ := List.mem_map.mp member
  obtain ⟨leaf,_,skew⟩ := coversRange_sound _ sg.cover gamma
  exact leaf.witness.excludes leaf.checked hn f previous bad ⟨rho,beta,skew⟩

theorem excludes_interval (bands : List MomentCases) {lo hi : ℚ}
    (covered : coversRange MomentCases.rho lo hi bands) {n : ℕ} (hn : 40 ≤ n)
    {P : ProbabilityMeasure ℝ} {H : ℝ} (f : FirstViolation n P H)
    (previous : optimalConstant (n-1) ≤ esseenConstant) (bad : esseenConstant < optimalConstant n)
    (rho : (RationalRange.mk lo hi).Contains (thirdAbsoluteMoment P)) : False := by
  obtain ⟨b,_,physical⟩ := coversRange_sound _ covered rho
  exact b.excludes hn f previous bad physical

end Sharp.UniformTail.OuterMoment
#print axioms Sharp.UniformTail.OuterMoment.excludes_interval
