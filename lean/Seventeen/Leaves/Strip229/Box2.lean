module

public import Seventeen.CountPlacement.Strip229

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip229

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input12 : CountLeafInput :=
  ⟨(49/64),
   [],
   [⟨5, (229/840), (23/84), (-1/2), (-560252313/1250000000), (18385439251/10000000000), (-8125000000000000000/96523556061049842417), 2⟩],
   [⟨5, (229/840), (23/84), 0, (800919333/10000000000), (18385439251/10000000000), (36250000000000000000000/193047112165439114704989), 3⟩],
   (10716794375000/12980592472367)⟩

theorem checked12 : input12.check 17 strip229Cell12 strip229Box2.domain := by decide +kernel

def input13 : CountLeafInput :=
  ⟨(49/64),
   [],
   [⟨5, (229/840), (23/84), 0, (800919333/10000000000), (18385439251/10000000000), (36250000000000000000000/193047112165439114704989), 3⟩],
   [⟨5, (229/840), (23/84), (1/2), (5813355397/10000000000), (18385439251/10000000000), (88750000000000000000000/193047112165439114704989), 3⟩],
   (1284821728008163317/853986346866250000)⟩

theorem checked13 : input13.check 17 strip229Cell13 strip229Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip229Box2.domain 17)
  | 12 => some ⟨strip229Cell12, input12.certify checked12⟩
  | 13 => some ⟨strip229Cell13, input13.certify checked13⟩
  | _ => none

theorem covers2 : strip229Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip229
