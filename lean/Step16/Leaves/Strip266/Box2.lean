module

public import Step16.CountPlacement.Strip266

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip266

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input11 : CountLeafInput :=
  ⟨(55/64),
   [(-3/8), (1163/1024)],
   [⟨5, (19/60), (89/280), 0, (27567089/2500000000), (18625744747/10000000000), (-750000000/16297526651), 2⟩],
   [⟨5, (19/60), (89/280), (1/2), (5151441983/10000000000), (18625744747/10000000000), (29000000000000000000000/130380213236032595053309), 3⟩],
   (129658750000/150988438727)⟩

theorem checked11 : input11.check 16 strip266Cell11 strip266Box2.domain := by decide +kernel

def input12 : CountLeafInput :=
  ⟨(43/64),
   [1],
   [⟨6, (19/60), (89/280), (-1/2), (-3936580249/10000000000), (18625744747/10000000000), (29000000000000000000000/130380213236032595053309), 3⟩],
   [⟨6, (19/60), (89/280), 0, (329348759/2000000000), (18625744747/10000000000), (64000000000000000000000/130380213236032595053309), 3⟩],
   (3533372192979180063/3019768774540000000)⟩

theorem checked12 : input12.check 16 strip266Cell12 strip266Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip266Box2.domain 16)
  | 11 => some ⟨strip266Cell11, input11.certify checked11⟩
  | 12 => some ⟨strip266Cell12, input12.certify checked12⟩
  | _ => none

theorem covers2 : strip266Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip266
