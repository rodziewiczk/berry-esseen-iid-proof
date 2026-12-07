module

public import Seventeen.CountPlacement.Strip230

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip230

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input13 : CountLeafInput :=
  ⟨(49/64),
   [],
   [⟨5, (23/84), (11/40), (-1/2), (-4507673243/10000000000), (3682051059/2000000000), (-875000000000000000000/9205127645331248420779), 2⟩],
   [⟨5, (23/84), (11/40), 0, (759816847/10000000000), (3682051059/2000000000), (65000000000000000000/368205105895801352199), 2⟩],
   (1214802750/1564037743)⟩

theorem checked13 : input13.check 17 strip230Cell13 strip230Box2.domain := by decide +kernel

def input14 : CountLeafInput :=
  ⟨(49/64),
   [],
   [⟨5, (23/84), (11/40), 0, (759816847/10000000000), (3682051059/2000000000), (65000000000000000000/368205105895801352199), 2⟩],
   [⟨5, (23/84), (11/40), (1/2), (1443398483/2500000000), (3682051059/2000000000), (55000000000000000000/122735035298600450733), 3⟩],
   (146576830394762092899/97752358937500000000)⟩

theorem checked14 : input14.check 17 strip230Cell14 strip230Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip230Box2.domain 17)
  | 13 => some ⟨strip230Cell13, input13.certify checked13⟩
  | 14 => some ⟨strip230Cell14, input14.certify checked14⟩
  | _ => none

theorem covers2 : strip230Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip230
