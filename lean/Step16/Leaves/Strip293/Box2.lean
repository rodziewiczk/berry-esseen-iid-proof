module

public import Step16.CountPlacement.Strip293

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip293

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input13 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨6, (293/840), (7/20), (-1/2), (-2417850299/5000000000), (19078784029/10000000000), (-250000000/4769696007), 2⟩],
   [⟨6, (293/840), (7/20), 0, (418958783/10000000000), (19078784029/10000000000), (500000000000000000000/2384848004000596212001), 3⟩],
   (589807680000000/763841295479903)⟩

theorem checked13 : input13.check 16 strip293Cell13 strip293Box2.domain := by decide +kernel

def input14 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨6, (293/840), (7/20), 0, (418958783/10000000000), (19078784029/10000000000), (500000000000000000000/2384848004000596212001), 3⟩],
   [⟨6, (293/840), (7/20), (1/2), (107688813/200000000), (19078784029/10000000000), (1125000000000000000000/2384848004000596212001), 3⟩],
   (456185179092729135357/477400809674939375000)⟩

theorem checked14 : input14.check 16 strip293Cell14 strip293Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip293Box2.domain 16)
  | 13 => some ⟨strip293Cell13, input13.certify checked13⟩
  | 14 => some ⟨strip293Cell14, input14.certify checked14⟩
  | _ => none

theorem covers2 : strip293Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip293
