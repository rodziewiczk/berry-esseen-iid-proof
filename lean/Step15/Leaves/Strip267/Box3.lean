module

public import Step15.CountPlacement.Strip267

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip267

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input25 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨5, (89/280), (67/210), (-1/2), (-4796593813/10000000000), (722090691/400000000), (-20000000000000000000000/126365870902646764080783), 2⟩],
   [⟨5, (89/280), (67/210), 0, (95969919/2500000000), (722090691/400000000), (19531250000000000000/164538894439831087281), 2⟩],
   (18152225000000/39577379362907)⟩

theorem checked25 : input25.check 15 strip267Cell25 strip267Box3.domain := by decide +kernel

def input26 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨5, (89/280), (67/210), 0, (95969919/2500000000), (722090691/400000000), (19531250000000000000/164538894439831087281), 2⟩],
   [⟨5, (89/280), (67/210), (1/4), (2932545319/10000000000), (722090691/400000000), (126953125000000000000/493616683319493261843), 3⟩],
   (37700775000000/39577379362907)⟩

theorem checked26 : input26.check 15 strip267Cell26 strip267Box3.domain := by decide +kernel

def input27 : CountLeafInput :=
  ⟨(25/32),
   [0],
   [⟨5, (89/280), (67/210), (1/4), (2932545319/10000000000), (722090691/400000000), (126953125000000000000/493616683319493261843), 3⟩],
   [⟨5, (89/280), (67/210), (1/2), (5392171711/10000000000), (722090691/400000000), (195312500000000000000/493616683319493261843), 3⟩],
   (67989676725060026937/49471724203633750000)⟩

theorem checked27 : input27.check 15 strip267Cell27 strip267Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip267Box3.domain 15)
  | 25 => some ⟨strip267Cell25, input25.certify checked25⟩
  | 26 => some ⟨strip267Cell26, input26.certify checked26⟩
  | 27 => some ⟨strip267Cell27, input27.certify checked27⟩
  | _ => none

theorem covers3 : strip267Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step15.Leaves.Strip267
