module

public import Step15.CountPlacement.Strip282

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip282

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(55/64),
   [1],
   [⟨5, (47/140), (283/840), (-3/4), (-3653955251/5000000000), (4576433621/2500000000), (-18750000000000000000000/42713380455657326520077), 3⟩],
   [⟨5, (47/140), (283/840), (-1/2), (-986997557/2000000000), (4576433621/2500000000), (-38750000000000000000000/128140141366971979560231), 2⟩],
   (-31340456544132061565434756779776498073/36381071688663430925950000000000000000)⟩

theorem checked0 : input0.check 15 strip282Cell0 strip282Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨5, (47/140), (283/840), (-1/2), (-986997557/2000000000), (4576433621/2500000000), (-38750000000000000000000/128140141366971979560231), 2⟩],
   [⟨5, (47/140), (283/840), 0, (67180469/10000000000), (4576433621/2500000000), (-1250000000000000000000/42713380455657326520077), 2⟩],
   (-115163536371650536393029/187773273231811256392000)⟩

theorem checked1 : input1.check 15 strip282Cell1 strip282Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip282Box0.domain 15)
  | 0 => some ⟨strip282Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip282Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip282Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip282
