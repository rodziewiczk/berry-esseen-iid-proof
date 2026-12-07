module

public import Step15.CountPlacement.Strip334

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip334

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input4 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨6, (167/420), (223/560), 0, 0, (18959417253/10000000000), (3906250000000000000/276491501607547119117), 2⟩, ⟨6, (223/560), (67/168), 0, 0, (18964196037/10000000000), (19531250000000000000/2074208941673882824923), 2⟩],
   [⟨6, (167/420), (67/168), (1/2), (2489809043/5000000000), (18964196037/10000000000), (566406250000000000000/2074208941673882824923), 3⟩],
   (256033698718882677663/344631482028845000000)⟩

theorem checked4 : input4.check 15 strip334Cell4 strip334Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip334Box2.domain 15)
  | 4 => some ⟨strip334Cell4, input4.certify checked4⟩
  | _ => none

theorem covers2 : strip334Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip334
