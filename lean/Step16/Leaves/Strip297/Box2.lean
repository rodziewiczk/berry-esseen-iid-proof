module

public import Step16.CountPlacement.Strip297

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip297

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input10 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨6, (99/280), (149/420), (-1/2), (-153308993/312500000), (19137644399/10000000000), (-9250000000/100472633079), 2⟩],
   [⟨6, (99/280), (149/420), 0, (303662063/10000000000), (19137644399/10000000000), (680000000000000000000/4018905324001004726331), 2⟩],
   (17872960000000/28555605145947)⟩

theorem checked10 : input10.check 16 strip297Cell10 strip297Box2.domain := by decide +kernel

def input11 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨6, (99/280), (149/420), 0, (303662063/10000000000), (19137644399/10000000000), (680000000000000000000/4018905324001004726331), 2⟩],
   [⟨6, (99/280), (149/420), (1/2), (1320261553/2500000000), (19137644399/10000000000), (1730000000000000000000/4018905324001004726331), 3⟩],
   (565825881253589138/608429086916484375)⟩

theorem checked11 : input11.check 16 strip297Cell11 strip297Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip297Box2.domain 16)
  | 10 => some ⟨strip297Cell10, input10.certify checked10⟩
  | 11 => some ⟨strip297Cell11, input11.certify checked11⟩
  | _ => none

theorem covers2 : strip297Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip297
