module

public import Step16.CountPlacement.Strip222

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip222

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input11 : CountLeafInput :=
  ⟨(43/64),
   [(3/2)],
   [⟨5, (37/140), (223/840), (-5/8), (-5227416569/10000000000), (3532691509/2000000000), (26750000000000000000000/370932608508092733152127), 2⟩],
   [⟨5, (37/140), (223/840), (-1/2), (-3769632279/10000000000), (3532691509/2000000000), (53000000000000000000000/370932608508092733152127), 2⟩],
   (5306035000000/8402342719009)⟩

theorem checked11 : input11.check 16 strip222Cell11 strip222Box2.domain := by decide +kernel

def input12 : CountLeafInput :=
  ⟨(43/64),
   [(3/2)],
   [⟨5, (37/140), (223/840), (-1/2), (-3769632279/10000000000), (3532691509/2000000000), (53000000000000000000000/370932608508092733152127), 2⟩],
   [⟨5, (37/140), (223/840), (-1/4), (-226257503/2500000000), (3532691509/2000000000), (105500000000000000000000/370932608508092733152127), 3⟩],
   (10193172500000/8402342719009)⟩

theorem checked12 : input12.check 16 strip222Cell12 strip222Box2.domain := by decide +kernel

def input13 : CountLeafInput :=
  ⟨(43/64),
   [2],
   [⟨5, (37/140), (223/840), (-1/4), (-226257503/2500000000), (3532691509/2000000000), (105500000000000000000000/370932608508092733152127), 3⟩],
   [⟨5, (37/140), (223/840), 0, (114884359/625000000), (3532691509/2000000000), (158000000000000000000000/370932608508092733152127), 3⟩],
   (133406345499645917391/84023427190090000000)⟩

theorem checked13 : input13.check 16 strip222Cell13 strip222Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip222Box2.domain 16)
  | 11 => some ⟨strip222Cell11, input11.certify checked11⟩
  | 12 => some ⟨strip222Cell12, input12.certify checked12⟩
  | 13 => some ⟨strip222Cell13, input13.certify checked13⟩
  | _ => none

theorem covers2 : strip222Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip222
