module

public import Eighteen.CountPlacement.Strip260

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip260

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input9 : CountLeafInput :=
  ⟨(25/32),
   [(3/2)],
   [⟨6, (13/42), (87/280), (-1/2), (-4699697187/10000000000), (19634348807/10000000000), (-1300000000000000000000/27488088328587049452807), 2⟩],
   [⟨6, (13/42), (87/280), 0, (283743877/5000000000), (19634348807/10000000000), (29687500000000000000/143167126742360549059), 3⟩],
   (251338500000/290476821973)⟩

theorem checked9 : input9.check 18 strip260Cell9 strip260Box2.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨6, (13/42), (87/280), 0, (283743877/5000000000), (19634348807/10000000000), (29687500000000000000/143167126742360549059), 3⟩],
   [⟨6, (13/42), (87/280), (1/2), (347176001/625000000), (19634348807/10000000000), (198437500000000000000/429501380227081647177), 3⟩],
   (316351314977669051577/290476821973000000000)⟩

theorem checked10 : input10.check 18 strip260Cell10 strip260Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip260Box2.domain 18)
  | 9 => some ⟨strip260Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip260Cell10, input10.certify checked10⟩
  | _ => none

theorem covers2 : strip260Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip260
