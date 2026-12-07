module

public import UniformTail.ParentEntrance

/-! The last acquisition of the manuscript checker stores the strip,
the geometry before its last variance update, the scaled defect bound
and the two support radii after the final contact test. -/

@[expose] public section
open Real MeasureTheory BerryEsseen Sharp.IidCounts Sharp.ClusterSide
namespace Sharp.UniformTail

structure Entrance where
  strip : StripData
  penultimate : Geometry
  allowance : ℚ
  leftRadius : ℚ
  rightRadius : ℚ

def Entrance.check (e : Entrance) (group : Group) : Bool :=
  group.entranceCheck e.strip e.penultimate e.allowance e.leftRadius e.rightRadius

end Sharp.UniformTail
