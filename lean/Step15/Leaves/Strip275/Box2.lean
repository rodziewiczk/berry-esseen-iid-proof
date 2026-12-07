module

public import Step15.CountPlacement.Strip275

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip275

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input11 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (55/168), (23/70), 0, (47864623/2500000000), (18191161793/10000000000), (78125000000000000000/1989658321040382151887), 2⟩],
   [⟨5, (55/168), (23/70), (1/4), (2734875613/10000000000), (18191161793/10000000000), (39062500000000000000/221073146782264683543), 2⟩],
   (477543150000/729108945037)⟩

theorem checked11 : input11.check 15 strip275Cell11 strip275Box2.domain := by decide +kernel

def input12 : CountLeafInput :=
  ⟨(53/64),
   [0],
   [⟨5, (55/168), (23/70), (1/4), (2734875613/10000000000), (18191161793/10000000000), (39062500000000000000/221073146782264683543), 2⟩],
   [⟨5, (55/168), (23/70), (1/2), (2608684709/5000000000), (18191161793/10000000000), (625000000000000000000/1989658321040382151887), 3⟩],
   (75401550000/66282631367)⟩

theorem checked12 : input12.check 15 strip275Cell12 strip275Box2.domain := by decide +kernel

def input13 : CountLeafInput :=
  ⟨(41/64),
   [1],
   [⟨6, (55/168), (23/70), (-1/2), (-3565614227/10000000000), (18191161793/10000000000), (625000000000000000000/1989658321040382151887), 3⟩],
   [⟨6, (55/168), (23/70), 0, (527669577/2500000000), (18191161793/10000000000), (390625000000000000000/663219440346794050629), 4⟩],
   (432481917371245237503/364554472518500000000)⟩

theorem checked13 : input13.check 15 strip275Cell13 strip275Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip275Box2.domain 15)
  | 11 => some ⟨strip275Cell11, input11.certify checked11⟩
  | 12 => some ⟨strip275Cell12, input12.certify checked12⟩
  | 13 => some ⟨strip275Cell13, input13.certify checked13⟩
  | _ => none

theorem covers2 : strip275Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip275
