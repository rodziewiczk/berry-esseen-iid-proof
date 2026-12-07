module

public import SharpAll
public import BerryEsseen.Assembly.Sharpness

/-! The sharp inequality for every positive sample size, its optimality,
the limit of the optimal constants, and a single law realizing the limit. -/

public section
noncomputable section
namespace Sharp
open BerryEsseen Filter Topology

theorem upper_bound : SharpUpperBound :=
  fun n hn => (fixedIndexUpperBound_iff_optimalConstant_le n hn _).mpr (sharp_upper_all_indices hn)

theorem constant_optimal : ConstantOptimality :=
  constantOptimality_of_sharpUpperBound upper_bound

theorem optimal_constants_converge : OptimalConstantLimit :=
  optimalConstantLimit_of_sharpUpperBound upper_bound

theorem fixed_bernoulli_converges :
    Tendsto (fun n : ℕ => normalizedScore Pstar n) atTop (nhds esseenConstant) :=
  tendsto_normalizedScore_Pstar_of_sharpUpperBound upper_bound

end Sharp

/-- The three manuscript conclusions, bundled under the original public name. -/
theorem BerryEsseen.fullManuscriptStatement : BerryEsseen.FullManuscriptStatement :=
  ⟨Sharp.upper_bound, Sharp.constant_optimal, Sharp.optimal_constants_converge⟩
