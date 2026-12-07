module

public import SmallMoments.Boxes
public import SmallMoments.Checks.Box000
public import SmallMoments.Checks.Box001
public import SmallMoments.Checks.Box002
public import SmallMoments.Checks.Box003
public import SmallMoments.Checks.Box004
public import SmallMoments.Checks.Box005
public import SmallMoments.Checks.Box006
public import SmallMoments.Checks.Box007
public import SmallMoments.Checks.Box008
public import SmallMoments.Checks.Box009
public import SmallMoments.Checks.Box010
public import SmallMoments.Checks.Box011
public import SmallMoments.Checks.Box012
public import SmallMoments.Checks.Box013
public import SmallMoments.Checks.Box014
public import SmallMoments.Checks.Box015
public import SmallMoments.Checks.Box016
public import SmallMoments.Checks.Box017
public import SmallMoments.Checks.Box018
public import SmallMoments.Checks.Box019
public import SmallMoments.Checks.Box020
public import SmallMoments.Checks.Box021
public import SmallMoments.Checks.Box022
public import SmallMoments.Checks.Box023
public import SmallMoments.Checks.Box024
public import SmallMoments.Checks.Box025
public import SmallMoments.Checks.Box026
public import SmallMoments.Checks.Box027
public import SmallMoments.Checks.Box028
public import SmallMoments.Checks.Box029
public import SmallMoments.Checks.Box030
public import SmallMoments.Checks.Box031
public import SmallMoments.Checks.Box032
public import SmallMoments.Checks.Box033
public import SmallMoments.Checks.Box034
public import SmallMoments.Checks.Box035
public import SmallMoments.Checks.Box036
public import SmallMoments.Checks.Box037
public import SmallMoments.Checks.Box038
public import SmallMoments.Checks.Box039
public import SmallMoments.Checks.Box040

public section
noncomputable section
namespace Sharp.SmallMoments
open BerryEsseen

private theorem boxes_checked : ∀ i < 41,
    Target.two.holdsOn (Boxes.boxes i) ∧ Target.three.holdsOn (Boxes.boxes i) ∧
    Target.four.holdsOn (Boxes.boxes i) := by
  intro i hi
  interval_cases i
  · exact Data.Box000.bounds
  · exact Data.Box001.bounds
  · exact Data.Box002.bounds
  · exact Data.Box003.bounds
  · exact Data.Box004.bounds
  · exact Data.Box005.bounds
  · exact Data.Box006.bounds
  · exact Data.Box007.bounds
  · exact Data.Box008.bounds
  · exact Data.Box009.bounds
  · exact Data.Box010.bounds
  · exact Data.Box011.bounds
  · exact Data.Box012.bounds
  · exact Data.Box013.bounds
  · exact Data.Box014.bounds
  · exact Data.Box015.bounds
  · exact Data.Box016.bounds
  · exact Data.Box017.bounds
  · exact Data.Box018.bounds
  · exact Data.Box019.bounds
  · exact Data.Box020.bounds
  · exact Data.Box021.bounds
  · exact Data.Box022.bounds
  · exact Data.Box023.bounds
  · exact Data.Box024.bounds
  · exact Data.Box025.bounds
  · exact Data.Box026.bounds
  · exact Data.Box027.bounds
  · exact Data.Box028.bounds
  · exact Data.Box029.bounds
  · exact Data.Box030.bounds
  · exact Data.Box031.bounds
  · exact Data.Box032.bounds
  · exact Data.Box033.bounds
  · exact Data.Box034.bounds
  · exact Data.Box035.bounds
  · exact Data.Box036.bounds
  · exact Data.Box037.bounds
  · exact Data.Box038.bounds
  · exact Data.Box039.bounds
  · exact Data.Box040.bounds

/-- All three conclusions use the same moment partition and the same
successive conditioning steps. -/
theorem two_constant : optimalConstant 2 ≤ 2*Real.sqrt 2/7 := by
  have h := Target.two.upper Target.two_valid Boxes.boxes 41 Boxes.partition
    Boxes.covers_all (fun i hi => (boxes_checked i hi).1)
  convert h using 1
  all_goals norm_num [Target.two]
  ring

theorem three_constant : optimalConstant 3 ≤ 59*Real.sqrt 3/250 := by
  have h := Target.three.upper Target.three_valid Boxes.boxes 41 Boxes.partition
    Boxes.covers_all (fun i hi => (boxes_checked i hi).2.1)
  convert h using 1
  all_goals norm_num [Target.three]
  ring

theorem four_constant : optimalConstant 4 ≤ (40969/100000:ℝ) := by
  have h := Target.four.upper Target.four_valid Boxes.boxes 41 Boxes.partition
    Boxes.covers_all (fun i hi => (boxes_checked i hi).2.2)
  have sq : Real.sqrt (4:ℝ) = 2 := by
    rw [show (4:ℝ)=(2:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  convert h using 1 <;> norm_num [Target.four,sq]

#print axioms two_constant
#print axioms three_constant
#print axioms four_constant

end Sharp.SmallMoments
