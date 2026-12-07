module

public import Step16.CountPlacement.Strip287

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip287

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨5, (41/120), (115/336), (1/16), (685012223/10000000000), (18978669851/10000000000), (-10859375000/49819008351), 2⟩],
   [⟨5, (41/120), (115/336), (1/8), (656888281/5000000000), (18978669851/10000000000), (-9218750000/49819008351), 2⟩],
   (-74545371718390868161686919597241919/126886948000605955660000000000000000)⟩

theorem checked2 : input2.check 16 strip287Cell2 strip287Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨5, (115/336), (12/35), (1/16), (8565933/125000000), (1898656883/1000000000), (-2468750000/11075498483), 2⟩],
   [⟨5, (115/336), (12/35), (1/8), (1313928939/10000000000), (1898656883/1000000000), (-6312500000/33226495449), 2⟩],
   (-489102938751451246837725361804141469/810903398948601368475000000000000000)⟩

theorem checked3 : input3.check 16 strip287Cell3 strip287Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨5, (41/120), (383/1120), (1/8), (272862133/2000000000), (758988317/400000000), (-6062500000/33205738867), 2⟩],
   [⟨5, (41/120), (383/1120), (5/32), (1680378459/10000000000), (758988317/400000000), (-5515625000/33205738867), 2⟩],
   (-154613472930343750000/288846805348536864763)⟩

theorem checked4 : input4.check 16 strip287Cell4 strip287Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨5, (383/1120), (115/336), (1/8), (1364347461/10000000000), (18978669851/10000000000), (-9218750000/49819008351), 2⟩],
   [⟨5, (383/1120), (115/336), (5/32), (1680408171/10000000000), (18978669851/10000000000), (-8398437500/49819008351), 2⟩],
   (-12307110264478050000000/22668674493088002348167)⟩

theorem checked5 : input5.check 16 strip287Cell5 strip287Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(3/4),
   [(5/4)],
   [⟨6, (41/120), (383/1120), (-27/32), (-4116962983/5000000000), (758988317/400000000), (-5515625000/33205738867), 2⟩],
   [⟨6, (41/120), (383/1120), (-13/16), (-7900829461/10000000000), (758988317/400000000), (-4968750000/33205738867), 2⟩],
   (-139454539512238281250/288846805348536864763)⟩

theorem checked6 : input6.check 16 strip287Cell6 strip287Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(3/4),
   [(5/4)],
   [⟨6, (383/1120), (115/336), (-27/32), (-1029528693/1250000000), (18978669851/10000000000), (-8398437500/49819008351), 2⟩],
   [⟨6, (383/1120), (115/336), (-13/16), (-61746621/78125000), (18978669851/10000000000), (-7578125000/49819008351), 2⟩],
   (-11119712565910331250000/22668674493088002348167)⟩

theorem checked7 : input7.check 16 strip287Cell7 strip287Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨5, (115/336), (1151/3360), (1/8), (136443097/1000000000), (4745655871/2500000000), (-1868750000/9965877327), 2⟩],
   [⟨5, (115/336), (1151/3360), (5/32), (840242387/5000000000), (4745655871/2500000000), (-1704687500/9965877327), 2⟩],
   (-1253419861837500000/2276762210549638003)⟩

theorem checked8 : input8.check 16 strip287Cell8 strip287Box1.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨5, (1151/3360), (12/35), (1/8), (1364561141/10000000000), (1898656883/1000000000), (-6312500000/33226495449), 2⟩],
   [⟨5, (1151/3360), (12/35), (5/32), (1680608229/10000000000), (1898656883/1000000000), (-1921875000/11075498483), 2⟩],
   (-9055439522807750000000/16224825773184001155447)⟩

theorem checked9 : input9.check 16 strip287Cell9 strip287Box1.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(3/4),
   [(5/4)],
   [⟨6, (115/336), (1151/3360), (-27/32), (-8238479991/10000000000), (4745655871/2500000000), (-1704687500/9965877327), 2⟩],
   [⟨6, (115/336), (1151/3360), (-13/16), (-7906251451/10000000000), (4745655871/2500000000), (-1540625000/9965877327), 2⟩],
   (-339183221226983437500/680751900954341762897)⟩

theorem checked10 : input10.check 16 strip287Cell10 strip287Box1.domain := by decide +kernel

def input11 : CountLeafInput :=
  ⟨(3/4),
   [(5/4)],
   [⟨6, (1151/3360), (12/35), (-27/32), (-2060169389/2500000000), (1898656883/1000000000), (-1921875000/11075498483), 2⟩],
   [⟨6, (1151/3360), (12/35), (-13/16), (-1581776321/2000000000), (1898656883/1000000000), (-5218750000/33226495449), 2⟩],
   (-482874634513093750000/954401516069647126791)⟩

theorem checked11 : input11.check 16 strip287Cell11 strip287Box1.domain := by decide +kernel

def input12 : CountLeafInput :=
  ⟨(3/4),
   [1],
   [⟨6, (41/120), (12/35), (-13/16), (-8061266209/10000000000), (1898656883/1000000000), (-5218750000/33226495449), 2⟩],
   [⟨6, (41/120), (12/35), (-3/4), (-7393794093/10000000000), (1898656883/1000000000), (-1375000000/11075498483), 2⟩],
   (-54196017908093750000/144683161631805145209)⟩

theorem checked12 : input12.check 16 strip287Cell12 strip287Box1.domain := by decide +kernel

def input13 : CountLeafInput :=
  ⟨(3/4),
   [1],
   [⟨6, (41/120), (12/35), (-3/4), (-7393794093/10000000000), (1898656883/1000000000), (-1375000000/11075498483), 2⟩],
   [⟨6, (41/120), (12/35), (-1/2), (-587972567/1250000000), (1898656883/1000000000), (31250000000000000000/4153311932001038327983), 2⟩],
   (484800000/7778002457)⟩

theorem checked13 : input13.check 16 strip287Cell13 strip287Box1.domain := by decide +kernel

def input14 : CountLeafInput :=
  ⟨(3/4),
   [],
   [⟨6, (41/120), (12/35), (-1/2), (-587972567/1250000000), (1898656883/1000000000), (31250000000000000000/4153311932001038327983), 2⟩],
   [⟨6, (41/120), (12/35), 0, (620469719/10000000000), (1898656883/1000000000), (1125000000000000000000/4153311932001038327983), 3⟩],
   (81389647105272513/243062576781250000)⟩

theorem checked14 : input14.check 16 strip287Cell14 strip287Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip287Box1.domain 16)
  | 2 => some ⟨strip287Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip287Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip287Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip287Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip287Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip287Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip287Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip287Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip287Cell10, input10.certify checked10⟩
  | 11 => some ⟨strip287Cell11, input11.certify checked11⟩
  | 12 => some ⟨strip287Cell12, input12.certify checked12⟩
  | 13 => some ⟨strip287Cell13, input13.certify checked13⟩
  | 14 => some ⟨strip287Cell14, input14.certify checked14⟩
  | _ => none

theorem covers1 : strip287Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip287
