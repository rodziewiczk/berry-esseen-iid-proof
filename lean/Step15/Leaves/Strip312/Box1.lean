module

public import Step15.CountPlacement.Strip312

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip312

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨1,
   [(-3/8), (4399/4096)],
   [⟨5, (13/35), (125/336), 0, 0, (9359929781/5000000000), (-8125000000000000000000/26207803386085908929559), 2⟩, ⟨5, (125/336), (313/840), 0, 0, (18725948293/10000000000), (-20625000000000000000000/65540819015796099545521), 2⟩],
   [⟨5, (13/35), (313/840), (1/4), (2462433823/10000000000), (18725948293/10000000000), (-11875000000000000000000/65540819015796099545521), 2⟩],
   (-79218322936427582970019394412520563417/150397283008459876532000000000000000000)⟩

theorem checked2 : input2.check 15 strip312Cell2 strip312Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨1,
   [0],
   [⟨5, (13/35), (313/840), (1/4), (2462433823/10000000000), (18725948293/10000000000), (-11875000000000000000000/65540819015796099545521), 2⟩],
   [⟨5, (13/35), (313/840), (1/2), (5049254411/10000000000), (18725948293/10000000000), (-3125000000000000000000/65540819015796099545521), 2⟩],
   (-4418726059863281250/37599320752114969133)⟩

theorem checked3 : input3.check 15 strip312Cell3 strip312Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(49/64),
   [],
   [⟨6, (13/35), (313/840), (-1/2), (-304566547/625000000), (18725948293/10000000000), (-3125000000000000000000/65540819015796099545521), 2⟩],
   [⟨6, (13/35), (313/840), 0, (76555513/2000000000), (18725948293/10000000000), (898437500000000000000/4096301189335528988997), 3⟩],
   (2288138271753114109/6503124536480000000)⟩

theorem checked4 : input4.check 15 strip312Cell4 strip312Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip312Box1.domain 15)
  | 2 => some ⟨strip312Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip312Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip312Cell4, input4.certify checked4⟩
  | _ => none

theorem covers1 : strip312Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip312
