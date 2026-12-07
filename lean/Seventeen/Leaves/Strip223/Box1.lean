module

public import Seventeen.CountPlacement.Strip223

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip223

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input3 : CountLeafInput :=
  ⟨(47/64),
   [],
   [⟨5, (223/840), (4/15), (-1/2), (-268807931/625000000), (18233059109/10000000000), (-1000000000000000000000/54699177322962310607337), 2⟩],
   [⟨5, (223/840), (4/15), 0, (1076969763/10000000000), (18233059109/10000000000), (250000000000000000000/976771023845444535417), 3⟩],
   (342658155000000/303791598367063)⟩

theorem checked3 : input3.check 17 strip223Cell3 strip223Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(47/64),
   [],
   [⟨5, (223/840), (4/15), 0, (1076969763/10000000000), (18233059109/10000000000), (250000000000000000000/976771023845444535417), 3⟩],
   [⟨5, (223/840), (4/15), (1/2), (6080906539/10000000000), (18233059109/10000000000), (3625000000000000000000/6837397166918111747919), 4⟩],
   (2327643960604015332951/1518957991835315000000)⟩

theorem checked4 : input4.check 17 strip223Cell4 strip223Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip223Box1.domain 17)
  | 3 => some ⟨strip223Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip223Cell4, input4.certify checked4⟩
  | _ => none

theorem covers1 : strip223Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip223
