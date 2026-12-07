module

public import SmallMoments.E4.AllTables
public import SmallMoments.E4.Assembly
public import SmallMoments.E4.LowTen
public import SmallMoments.E4.LowEleven
public import SmallMoments.E4.LowTwelve

/-! The closed E.4 band includes 71/50. The three panel arguments
apply strictly below that endpoint. Each step needs only its predecessor. -/

public section
open BerryEsseen
namespace Sharp.SmallMoments.Compact

theorem nine_to_ten (pred : optimalConstant 9 ≤ esseenConstant) :
    optimalConstant 10 ≤ esseenConstant :=
  step_of_tables (n:=10) (Or.inl rfl) certified_tables pred
    (fun first bad low => low_moment_10_excluded first pred bad low)

theorem ten_to_eleven (pred : optimalConstant 10 ≤ esseenConstant) :
    optimalConstant 11 ≤ esseenConstant :=
  step_of_tables (n:=11) (Or.inr (Or.inl rfl)) certified_tables pred
    (fun first bad low => low_moment_11_excluded first pred bad low)

theorem eleven_to_twelve (pred : optimalConstant 11 ≤ esseenConstant) :
    optimalConstant 12 ≤ esseenConstant :=
  step_of_tables (n:=12) (Or.inr (Or.inr rfl)) certified_tables pred
    (fun first bad low => low_moment_12_excluded first pred bad low)

end Sharp.SmallMoments.Compact
