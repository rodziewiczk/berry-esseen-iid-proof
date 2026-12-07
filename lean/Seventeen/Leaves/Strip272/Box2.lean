module

public import Seventeen.CountPlacement.Strip272

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip272

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input11 : CountLeafInput :=
  ⟨(49/64),
   [(3/2)],
   [⟨6, (34/105), (13/40), (-1/2), (-4688672057/10000000000), (3862317957/2000000000), (-125000000000000000000/9655794890539487036633), 2⟩],
   [⟨6, (34/105), (13/40), (-1/4), (-403047119/2000000000), (3862317957/2000000000), (1125000000000000000000/9655794892603381723691), 2⟩],
   (1348326328125/2823947432926)⟩

theorem checked11 : input11.check 17 strip272Cell11 strip272Box2.domain := by decide +kernel

def input12 : CountLeafInput :=
  ⟨(49/64),
   [],
   [⟨6, (34/105), (13/40), (-1/4), (-403047119/2000000000), (3862317957/2000000000), (1125000000000000000000/9655794892603381723691), 2⟩],
   [⟨6, (34/105), (13/40), 0, (616608583/10000000000), (3862317957/2000000000), (2375000000000000000000/9655794892603381723691), 3⟩],
   (1361416875000/1411973716463)⟩

theorem checked12 : input12.check 17 strip272Cell12 strip272Box2.domain := by decide +kernel

def input13 : CountLeafInput :=
  ⟨(49/64),
   [],
   [⟨6, (34/105), (13/40), 0, (616608583/10000000000), (3862317957/2000000000), (2375000000000000000000/9655794892603381723691), 3⟩],
   [⟨6, (34/105), (13/40), (1/4), (1580473093/5000000000), (3862317957/2000000000), (3625000000000000000000/9655794892603381723691), 3⟩],
   (4097341171875/2823947432926)⟩

theorem checked13 : input13.check 17 strip272Cell13 strip272Box2.domain := by decide +kernel

def input14 : CountLeafInput :=
  ⟨(49/64),
   [0],
   [⟨6, (34/105), (13/40), (1/4), (1580473093/5000000000), (3862317957/2000000000), (3625000000000000000000/9655794892603381723691), 3⟩],
   [⟨6, (34/105), (13/40), (1/2), (698093571/1250000000), (3862317957/2000000000), (4875000000000000000000/9655794892603381723691), 3⟩],
   (3039060484992613725189/1807326357072640000000)⟩

theorem checked14 : input14.check 17 strip272Cell14 strip272Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip272Box2.domain 17)
  | 11 => some ⟨strip272Cell11, input11.certify checked11⟩
  | 12 => some ⟨strip272Cell12, input12.certify checked12⟩
  | 13 => some ⟨strip272Cell13, input13.certify checked13⟩
  | 14 => some ⟨strip272Cell14, input14.certify checked14⟩
  | _ => none

theorem covers2 : strip272Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip272
