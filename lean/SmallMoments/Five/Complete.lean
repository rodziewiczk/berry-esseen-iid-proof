module

public import SmallMoments.Five.Boxes
public import SmallMoments.Five.Box000
public import SmallMoments.Five.Box001
public import SmallMoments.Five.Box002
public import SmallMoments.Five.Box003
public import SmallMoments.Five.Box004
public import SmallMoments.Five.Box005
public import SmallMoments.Five.Box006
public import SmallMoments.Five.Box007
public import SmallMoments.Five.Box008
public import SmallMoments.Five.Box009
public import SmallMoments.Five.Box010
public import SmallMoments.Five.Box011
public import SmallMoments.Five.Box012
public import SmallMoments.Five.Box013
public import SmallMoments.Five.Box014
public import SmallMoments.Five.Box015
public import SmallMoments.Five.Box016
public import SmallMoments.Five.Box017
public import SmallMoments.Five.Box018
public import SmallMoments.Five.Box019
public import SmallMoments.Five.Box020
public import SmallMoments.Five.Box021
public import SmallMoments.Five.Box022
public import SmallMoments.Five.Box023
public import SmallMoments.Five.Box024
public import SmallMoments.Five.Box025
public import SmallMoments.Five.Box026
public import SmallMoments.Five.Box027
public import SmallMoments.Five.Box028
public import SmallMoments.Five.Box029
public import SmallMoments.Five.Box030
public import SmallMoments.Five.Box031
public import SmallMoments.Five.Box032
public import SmallMoments.Five.Box033
public import SmallMoments.Five.Box034
public import SmallMoments.Five.Box035
public import SmallMoments.Five.Box036

public section
noncomputable section
namespace Sharp.SmallMoments.Five
open BerryEsseen

private theorem boxes_checked : ∀ i < 37, Target.five.holdsOn (Boxes.boxes i) := by
  intro i hi
  interval_cases i
  · exact Box000.bound
  · exact Box001.bound
  · exact Box002.bound
  · exact Box003.bound
  · exact Box004.bound
  · exact Box005.bound
  · exact Box006.bound
  · exact Box007.bound
  · exact Box008.bound
  · exact Box009.bound
  · exact Box010.bound
  · exact Box011.bound
  · exact Box012.bound
  · exact Box013.bound
  · exact Box014.bound
  · exact Box015.bound
  · exact Box016.bound
  · exact Box017.bound
  · exact Box018.bound
  · exact Box019.bound
  · exact Box020.bound
  · exact Box021.bound
  · exact Box022.bound
  · exact Box023.bound
  · exact Box024.bound
  · exact Box025.bound
  · exact Box026.bound
  · exact Box027.bound
  · exact Box028.bound
  · exact Box029.bound
  · exact Box030.bound
  · exact Box031.bound
  · exact Box032.bound
  · exact Box033.bound
  · exact Box034.bound
  · exact Box035.bound
  · exact Box036.bound

/-- For five draws the same conditioning step gives a strict upper
bound below the rational threshold used in subsequent sample sizes. -/
theorem five_constant : optimalConstant 5 < (4097/10000 : ℝ) :=
  lt_of_le_of_lt (Target.five.upper Target.five_valid Boxes.boxes 37 Boxes.partition
    Boxes.covers_all boxes_checked) Target.five_comparison

#print axioms five_constant

end Sharp.SmallMoments.Five
