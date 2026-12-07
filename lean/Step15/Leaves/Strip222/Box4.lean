module

public import Step15.CountPlacement.Strip222

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip222

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input39 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨4, (37/140), (223/840), (1/8), (112274177/625000000), (17102569227/10000000000), (312500000000000000000/3741187019054624714421), 2⟩],
   [⟨4, (37/140), (223/840), (3/16), (1216704663/5000000000), (17102569227/10000000000), (449218750000000000000/3741187019054624714421), 2⟩],
   (4363515625000/8402342719009)⟩

theorem checked39 : input39.check 15 strip222Cell39 strip222Box4.domain := by decide +kernel

def input40 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨4, (37/140), (89/336), (3/16), (2536433883/10000000000), (17090305737/10000000000), (156250000000000000000/1246168126731857201187), 2⟩],
   [⟨4, (37/140), (89/336), (1/4), (634137929/2000000000), (17090305737/10000000000), (605468750000000000000/3738504380195571603561), 2⟩],
   (5585300000000/8402342719009)⟩

theorem checked40 : input40.check 15 strip222Cell40 strip222Box4.domain := by decide +kernel

def input41 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨4, (89/336), (223/840), (3/16), (2522431989/10000000000), (17102569227/10000000000), (449218750000000000000/3741187019054624714421), 2⟩],
   [⟨4, (89/336), (223/840), (1/4), (1578332829/5000000000), (17102569227/10000000000), (195312500000000000000/1247062339684874904807), 2⟩],
   (3462886000000/5389129965921)⟩

theorem checked41 : input41.check 15 strip222Cell41 strip222Box4.domain := by decide +kernel

def input42 : CountLeafInput :=
  ⟨(39/64),
   [(3/2)],
   [⟨5, (37/140), (223/840), (-3/4), (-611770289/1000000000), (17102569227/10000000000), (195312500000000000000/1247062339684874904807), 2⟩],
   [⟨5, (37/140), (223/840), (-1/2), (-1481533913/5000000000), (17102569227/10000000000), (1132812500000000000000/3741187019054624714421), 3⟩],
   (10472437500000/8402342719009)⟩

theorem checked42 : input42.check 15 strip222Cell42 strip222Box4.domain := by decide +kernel

def input43 : CountLeafInput :=
  ⟨(39/64),
   [(3/2)],
   [⟨5, (37/140), (223/840), (-1/2), (-1481533913/5000000000), (17102569227/10000000000), (1132812500000000000000/3741187019054624714421), 3⟩],
   [⟨5, (37/140), (223/840), 0, (358009419/1250000000), (17102569227/10000000000), (742187500000000000000/1247062339684874904807), 4⟩],
   (5608267710445166823/3360937087603600000)⟩

theorem checked43 : input43.check 15 strip222Cell43 strip222Box4.domain := by decide +kernel

def lookup4 : ℕ → Option (CertifiedRectangle strip222Box4.domain 15)
  | 39 => some ⟨strip222Cell39, input39.certify checked39⟩
  | 40 => some ⟨strip222Cell40, input40.certify checked40⟩
  | 41 => some ⟨strip222Cell41, input41.certify checked41⟩
  | 42 => some ⟨strip222Cell42, input42.certify checked42⟩
  | 43 => some ⟨strip222Cell43, input43.certify checked43⟩
  | _ => none

theorem covers4 : strip222Box4.checkLeaves lookup4 := by decide +kernel

end Sharp.Step15.Leaves.Strip222
