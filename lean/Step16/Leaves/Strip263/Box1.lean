module

public import Step16.CountPlacement.Strip263

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip263

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input3 : CountLeafInput :=
  ⟨(27/32),
   [(5/4)],
   [⟨5, (263/840), (11/35), (-1/2), (-4856004043/10000000000), (232115383/125000000), (-9250000000/32496153613), 2⟩],
   [⟨5, (263/840), (11/35), (-1/4), (-2372836313/10000000000), (232115383/125000000), (-4875000000/32496153613), 2⟩],
   (-15096659045998482416504710925438914581613/32355989021054531869010000000000000000000)⟩

theorem checked3 : input3.check 16 strip263Cell3 strip263Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨5, (263/840), (11/35), (-1/4), (-2372836313/10000000000), (232115383/125000000), (-4875000000/32496153613), 2⟩],
   [⟨5, (263/840), (11/35), 0, (40224969/2500000000), (232115383/125000000), (-500000000/32496153613), 2⟩],
   (-55866447217000000000/3235598902105453186901)⟩

theorem checked4 : input4.check 16 strip263Cell4 strip263Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨5, (263/840), (11/35), 0, (40224969/2500000000), (232115383/125000000), (-500000000/32496153613), 2⟩],
   [⟨5, (263/840), (11/35), (1/8), (1432483631/10000000000), (232115383/125000000), (337500000000000000000/6499230724001624807681), 2⟩],
   (32506446000000/140749886068243)⟩

theorem checked5 : input5.check 16 strip263Cell5 strip263Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨5, (263/840), (11/35), (1/8), (1432483631/10000000000), (232115383/125000000), (337500000000000000000/6499230724001624807681), 2⟩],
   [⟨5, (263/840), (11/35), (3/16), (2066970191/10000000000), (232115383/125000000), (556250000000000000000/6499230724001624807681), 2⟩],
   (611980621751780738037/1759373575853037500000)⟩

theorem checked6 : input6.check 16 strip263Cell6 strip263Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(21/32),
   [(5/4)],
   [⟨6, (5013579563800617/16000000000000000), (11/35), (-13/16), (-7480845457/10000000000), (232115383/125000000), (556250000000000000000/6499230724001624807681), 2⟩],
   [⟨6, (5013579563800617/16000000000000000), (11/35), (-3/4), (-1681158059/2500000000), (232115383/125000000), (25000000000000000000/209652604000052413151), 2⟩],
   (88813514267832125248000000000000000000000/255497236308709164660287451011465484061281)⟩

theorem checked7 : input7.check 16 strip263Cell7 strip263Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip263Box1.domain 16)
  | 3 => some ⟨strip263Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip263Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip263Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip263Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip263Cell7, input7.certify checked7⟩
  | _ => none

theorem covers1 : strip263Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip263
