module

public import Step15.CountPlacement.Strip222

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip222

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input44 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨4, (37/140), (89/336), (1/8), (949631739/5000000000), (17090305737/10000000000), (332031250000000000000/3738504380195571603561), 2⟩],
   [⟨4, (37/140), (89/336), (3/16), (2536433883/10000000000), (17090305737/10000000000), (156250000000000000000/1246168126731857201187), 2⟩],
   (4363515625000/8402342719009)⟩

theorem checked44 : input44.check 15 strip222Cell44 strip222Box5.domain := by decide +kernel

def input45 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨4, (89/336), (223/840), (1/8), (377081899/2000000000), (17102569227/10000000000), (312500000000000000000/3741187019054624714421), 2⟩],
   [⟨4, (89/336), (223/840), (3/16), (2522431989/10000000000), (17102569227/10000000000), (449218750000000000000/3741187019054624714421), 2⟩],
   (893648000000/1796376655307)⟩

theorem checked45 : input45.check 15 strip222Cell45 strip222Box5.domain := by decide +kernel

def input46 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨4, (37/140), (89/336), (3/16), (2536433883/10000000000), (17090305737/10000000000), (156250000000000000000/1246168126731857201187), 2⟩],
   [⟨4, (37/140), (89/336), (1/4), (634137929/2000000000), (17090305737/10000000000), (605468750000000000000/3738504380195571603561), 2⟩],
   (5585300000000/8402342719009)⟩

theorem checked46 : input46.check 15 strip222Cell46 strip222Box5.domain := by decide +kernel

def input47 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨4, (89/336), (223/840), (3/16), (2522431989/10000000000), (17102569227/10000000000), (449218750000000000000/3741187019054624714421), 2⟩],
   [⟨4, (89/336), (223/840), (7/32), (1419974813/5000000000), (17102569227/10000000000), (517578125000000000000/3741187019054624714421), 2⟩],
   (3071915000000/5389129965921)⟩

theorem checked47 : input47.check 15 strip222Cell47 strip222Box5.domain := by decide +kernel

def input48 : CountLeafInput :=
  ⟨(39/64),
   [(3/2)],
   [⟨5, (89/336), (223/840), (-25/32), (-200536997/312500000), (17102569227/10000000000), (517578125000000000000/3741187019054624714421), 2⟩],
   [⟨5, (89/336), (223/840), (-3/4), (-752202767/1250000000), (17102569227/10000000000), (195312500000000000000/1247062339684874904807), 2⟩],
   (3462886000000/5389129965921)⟩

theorem checked48 : input48.check 15 strip222Cell48 strip222Box5.domain := by decide +kernel

def input49 : CountLeafInput :=
  ⟨(39/64),
   [(3/2)],
   [⟨5, (37/140), (223/840), (-3/4), (-611770289/1000000000), (17102569227/10000000000), (195312500000000000000/1247062339684874904807), 2⟩],
   [⟨5, (37/140), (223/840), (-1/2), (-1481533913/5000000000), (17102569227/10000000000), (1132812500000000000000/3741187019054624714421), 3⟩],
   (10472437500000/8402342719009)⟩

theorem checked49 : input49.check 15 strip222Cell49 strip222Box5.domain := by decide +kernel

def input50 : CountLeafInput :=
  ⟨(39/64),
   [(3/2)],
   [⟨5, (37/140), (223/840), (-1/2), (-1481533913/5000000000), (17102569227/10000000000), (1132812500000000000000/3741187019054624714421), 3⟩],
   [⟨5, (37/140), (223/840), 0, (358009419/1250000000), (17102569227/10000000000), (742187500000000000000/1247062339684874904807), 4⟩],
   (5619279192976323021/3360937087603600000)⟩

theorem checked50 : input50.check 15 strip222Cell50 strip222Box5.domain := by decide +kernel

def lookup5 : ℕ → Option (CertifiedRectangle strip222Box5.domain 15)
  | 44 => some ⟨strip222Cell44, input44.certify checked44⟩
  | 45 => some ⟨strip222Cell45, input45.certify checked45⟩
  | 46 => some ⟨strip222Cell46, input46.certify checked46⟩
  | 47 => some ⟨strip222Cell47, input47.certify checked47⟩
  | 48 => some ⟨strip222Cell48, input48.certify checked48⟩
  | 49 => some ⟨strip222Cell49, input49.certify checked49⟩
  | 50 => some ⟨strip222Cell50, input50.certify checked50⟩
  | _ => none

theorem covers5 : strip222Box5.checkLeaves lookup5 := by decide +kernel

end Sharp.Step15.Leaves.Strip222
