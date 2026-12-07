module

public import UniformTail.SurvivingBranch
public import UniformTail.FamilyCover

/-! A group contains the physical bounds at the end of one refinement
and a finite cover of threshold and phase. A positive conditional
variance makes the binomial comparison strict at the attained optimum. -/

@[expose] public section
open Real MeasureTheory Set BerryEsseen Sharp.ConservationBudget Sharp.ClusterSide Sharp.FixedIndex
namespace Sharp.UniformTail

theorem noisy_family_excluded {b : SurvivingBranch} {e : Entrance} {m : ℕ} {family : Family m}
    {lookup : Fin m → Cell} (route : b.Checked e family.group) (entry : e.check family.group)
    (floor : family.group.floor ≤ 19) (cover : family.check lookup)
    (cells : ∀ i, (lookup i).Checked) : NoisyHullExcluded b.problem := by
  apply SurvivingBranch.excludes route entry floor
  intro n P H hn law previous low domain budget noise
  exact Family.excludes_noisy_maximizer cover cells law hn previous low domain budget noise

end Sharp.UniformTail
#print axioms Sharp.UniformTail.noisy_family_excluded
