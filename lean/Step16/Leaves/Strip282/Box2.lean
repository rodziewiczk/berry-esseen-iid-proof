module

public import Step16.CountPlacement.Strip282

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip282

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input7 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨5, (47/140), (113/336), 0, 0, (9448924341/5000000000), (-2000000000/9921370557), 2⟩, ⟨5, (113/336), (283/840), 0, 0, (18906081279/10000000000), (-20500000000/99256926699), 2⟩],
   [⟨5, (47/140), (283/840), (1/8), (30524331/250000000), (18906081279/10000000000), (-13937500000/99256926699), 2⟩],
   (-56866283458065322659588215318776083/132707773845716731168000000000000000)⟩

theorem checked7 : input7.check 16 strip282Cell7 strip282Box2.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨5, (47/140), (113/336), (1/8), (1322594779/10000000000), (9448924341/5000000000), (-1343750000/9921370557), 2⟩],
   [⟨5, (47/140), (113/336), (5/32), (819336737/5000000000), (9448924341/5000000000), (-1179687500/9921370557), 2⟩],
   (-43720939627438281250/115559796502668313639)⟩

theorem checked8 : input8.check 16 strip282Cell8 strip282Box2.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(47/64),
   [(5/4)],
   [⟨6, (47/140), (1129/3360), (-27/32), (-4088140733/5000000000), (4723429947/2500000000), (-5773437500/49596014433), 2⟩],
   [⟨6, (47/140), (1129/3360), (-13/16), (-7834297101/10000000000), (4723429947/2500000000), (-4953125000/49596014433), 2⟩],
   (-149848016587218359375/461948898208913843582)⟩

theorem checked9 : input9.check 16 strip282Cell9 strip282Box2.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(47/64),
   [(5/4)],
   [⟨6, (1129/3360), (113/336), (-27/32), (-127807891/156250000), (9448924341/5000000000), (-1179687500/9921370557), 2⟩],
   [⟨6, (1129/3360), (113/336), (-13/16), (-7838174187/10000000000), (9448924341/5000000000), (-1015625000/9921370557), 2⟩],
   (-66419767662419981250000/199774811167552811067673)⟩

theorem checked10 : input10.check 16 strip282Cell10 strip282Box2.domain := by decide +kernel

def input11 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨5, (113/336), (283/840), (1/8), (660429739/5000000000), (18906081279/10000000000), (-13937500000/99256926699), 2⟩],
   [⟨5, (113/336), (283/840), (5/32), (1636913563/10000000000), (18906081279/10000000000), (-12296875000/99256926699), 2⟩],
   (-3931634984025000000/9970730348780578871)⟩

theorem checked11 : input11.check 16 strip282Cell11 strip282Box2.domain := by decide +kernel

def input12 : CountLeafInput :=
  ⟨(47/64),
   [(5/4)],
   [⟨6, (113/336), (377/1120), (-27/32), (-255720933/312500000), (9450984589/5000000000), (-2007812500/16539223029), 2⟩],
   [⟨6, (113/336), (377/1120), (-13/16), (-784199157/1000000000), (9450984589/5000000000), (-578125000/5513074343), 2⟩],
   (-189181053492894531250/555520688030354362731)⟩

theorem checked12 : input12.check 16 strip282Cell12 strip282Box2.domain := by decide +kernel

def input13 : CountLeafInput :=
  ⟨(47/64),
   [(5/4)],
   [⟨6, (377/1120), (283/840), (-27/32), (-8186376249/10000000000), (18906081279/10000000000), (-12296875000/99256926699), 2⟩],
   [⟨6, (377/1120), (283/840), (-13/16), (-1961437387/2500000000), (18906081279/10000000000), (-10656250000/99256926699), 2⟩],
   (-8616116266531812500000/24716028749798909098537)⟩

theorem checked13 : input13.check 16 strip282Cell13 strip282Box2.domain := by decide +kernel

def input14 : CountLeafInput :=
  ⟨(47/64),
   [1],
   [⟨6, (47/140), (283/840), (-13/16), (-319997931/400000000), (18906081279/10000000000), (-10656250000/99256926699), 2⟩],
   [⟨6, (47/140), (283/840), (-3/4), (-3657635989/5000000000), (18906081279/10000000000), (-7375000000/99256926699), 2⟩],
   (-7986203557609375000/37324061394107830641)⟩

theorem checked14 : input14.check 16 strip282Cell14 strip282Box2.domain := by decide +kernel

def input15 : CountLeafInput :=
  ⟨(47/64),
   [1],
   [⟨6, (47/140), (283/840), (-3/4), (-3657635989/5000000000), (18906081279/10000000000), (-7375000000/99256926699), 2⟩],
   [⟨6, (47/140), (283/840), (-1/2), (-1141803993/2500000000), (18906081279/10000000000), (8984375000000000000/155088948000038772237), 2⟩],
   (1675590000000/6880530419797)⟩

theorem checked15 : input15.check 16 strip282Cell15 strip282Box2.domain := by decide +kernel

def input16 : CountLeafInput :=
  ⟨(47/64),
   [(7/4)],
   [⟨6, (47/140), (283/840), (-1/2), (-1141803993/2500000000), (18906081279/10000000000), (8984375000000000000/155088948000038772237), 2⟩],
   [⟨6, (47/140), (283/840), 0, (408345977/5000000000), (18906081279/10000000000), (50000000000000000000/155088948000038772237), 3⟩],
   (749722775559166227/2219525941870000000)⟩

theorem checked16 : input16.check 16 strip282Cell16 strip282Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip282Box2.domain 16)
  | 7 => some ⟨strip282Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip282Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip282Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip282Cell10, input10.certify checked10⟩
  | 11 => some ⟨strip282Cell11, input11.certify checked11⟩
  | 12 => some ⟨strip282Cell12, input12.certify checked12⟩
  | 13 => some ⟨strip282Cell13, input13.certify checked13⟩
  | 14 => some ⟨strip282Cell14, input14.certify checked14⟩
  | 15 => some ⟨strip282Cell15, input15.certify checked15⟩
  | 16 => some ⟨strip282Cell16, input16.certify checked16⟩
  | _ => none

theorem covers2 : strip282Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip282
