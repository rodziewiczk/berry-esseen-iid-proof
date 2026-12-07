module

public import Step15.CountPlacement.Strip267

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip267

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input19 : CountLeafInput :=
  ⟨(25/32),
   [1],
   [⟨5, (89/280), (67/210), (-5/8), (-6072024137/10000000000), (722090691/400000000), (-28750000000000000000000/126365870902646764080783), 2⟩],
   [⟨5, (89/280), (67/210), (-1/2), (-4796593813/10000000000), (722090691/400000000), (-20000000000000000000000/126365870902646764080783), 2⟩],
   (-1074972848247561069767316394878651/2306207553848037910742187500000000)⟩

theorem checked19 : input19.check 15 strip267Cell19 strip267Box2.domain := by decide +kernel

def input20 : CountLeafInput :=
  ⟨(25/32),
   [1],
   [⟨5, (89/280), (67/210), (-1/2), (-4796593813/10000000000), (722090691/400000000), (-20000000000000000000000/126365870902646764080783), 2⟩],
   [⟨5, (89/280), (67/210), (-3/8), (-175355729/500000000), (722090691/400000000), (-1250000000000000000000/14040652322516307120087), 2⟩],
   (-5236087500000000/20868849576771331)⟩

theorem checked20 : input20.check 15 strip267Cell20 strip267Box2.domain := by decide +kernel

def input21 : CountLeafInput :=
  ⟨(25/32),
   [(3/2)],
   [⟨5, (89/280), (67/210), (-3/8), (-175355729/500000000), (722090691/400000000), (-1250000000000000000000/14040652322516307120087), 2⟩],
   [⟨5, (89/280), (67/210), (-5/16), (-2859000667/10000000000), (722090691/400000000), (-6875000000000000000000/126365870902646764080783), 2⟩],
   (-149605001166796875000/1050892658137473915167)⟩

theorem checked21 : input21.check 15 strip267Cell21 strip267Box2.domain := by decide +kernel

def input22 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨5, (89/280), (107/336), (-5/16), (-275914483/1000000000), (18043300503/10000000000), (-6250000000000000000000/126303103514235960721493), 2⟩],
   [⟨5, (89/280), (107/336), (-1/4), (-263671941/1250000000), (18043300503/10000000000), (-1875000000000000000000/126303103514235960721493), 2⟩],
   (-355596665025000000000/11193924291272905358369)⟩

theorem checked22 : input22.check 15 strip267Cell22 strip267Box2.domain := by decide +kernel

def input23 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨5, (107/336), (67/210), (-5/16), (-1384972039/5000000000), (722090691/400000000), (-6875000000000000000000/126365870902646764080783), 2⟩],
   [⟨5, (107/336), (67/210), (-1/4), (-2121013877/10000000000), (722090691/400000000), (-2500000000000000000000/126365870902646764080783), 2⟩],
   (-72061752395390625000/1514796329333638645999)⟩

theorem checked23 : input23.check 15 strip267Cell23 strip267Box2.domain := by decide +kernel

def input24 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨5, (89/280), (67/210), (-1/4), (-441932987/2000000000), (722090691/400000000), (-2500000000000000000000/126365870902646764080783), 2⟩],
   [⟨5, (89/280), (67/210), 0, (95969919/2500000000), (722090691/400000000), (19531250000000000000/164538894439831087281), 2⟩],
   (42098747134873807/111172413940750000)⟩

theorem checked24 : input24.check 15 strip267Cell24 strip267Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip267Box2.domain 15)
  | 19 => some ⟨strip267Cell19, input19.certify checked19⟩
  | 20 => some ⟨strip267Cell20, input20.certify checked20⟩
  | 21 => some ⟨strip267Cell21, input21.certify checked21⟩
  | 22 => some ⟨strip267Cell22, input22.certify checked22⟩
  | 23 => some ⟨strip267Cell23, input23.certify checked23⟩
  | 24 => some ⟨strip267Cell24, input24.certify checked24⟩
  | _ => none

theorem covers2 : strip267Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip267
