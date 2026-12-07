module

public import Step16.CountPlacement.Strip304

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip304

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨5, (38/105), (1450857313580177/4000000000000000), (-1/2), (-44705503/100000000), (19231334613/10000000000), (-325857313580177/480783365300000), 4⟩],
   [⟨5, (38/105), (1450857313580177/4000000000000000), 0, (71528631/5000000000), (19231334613/10000000000), (-200857313580177/480783365300000), 3⟩],
   (-102585698893682809852625397508656371837000000/83905720083754721085152201734788737336204037)⟩

theorem checked0 : input0.check 16 strip304Cell0 strip304Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨5, (38/105), (61/168), 0, (10177709/1250000000), (9617839387/5000000000), (-2500000000/5940430209), 3⟩],
   [⟨5, (38/105), (61/168), (1/8), (661398709/5000000000), (9617839387/5000000000), (-35937500000/100987313553), 3⟩],
   (-14509078545939066323614090859688158421621/14105356930428252516320000000000000000000)⟩

theorem checked1 : input1.check 16 strip304Cell1 strip304Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨5, (38/105), (29/80), (1/8), (1421908929/10000000000), (4807221131/2500000000), (-168750000/480722113), 3⟩],
   [⟨5, (38/105), (29/80), (5/32), (1737608199/10000000000), (4807221131/2500000000), (-160937500/480722113), 2⟩],
   (-2083083788241015625/2064611910074334208)⟩

theorem checked2 : input2.check 16 strip304Cell2 strip304Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(13/16),
   [1],
   [⟨6, (38/105), (29/80), (-27/32), (-104111289/125000000), (4807221131/2500000000), (-160937500/480722113), 2⟩],
   [⟨6, (38/105), (29/80), (-13/16), (-1002953959/1250000000), (4807221131/2500000000), (-153125000/480722113), 2⟩],
   (-207190353544016796875/214719638647730757632)⟩

theorem checked3 : input3.check 16 strip304Cell3 strip304Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨5, (29/80), (61/168), (1/8), (714137971/5000000000), (9617839387/5000000000), (-35937500000/100987313553), 3⟩],
   [⟨5, (29/80), (61/168), (5/32), (871992011/5000000000), (9617839387/5000000000), (-34296875000/100987313553), 2⟩],
   (-104595120002781250000/102424503633657627021)⟩

theorem checked4 : input4.check 16 strip304Cell4 strip304Box0.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(67/64),
   [0, (7205/4096)],
   [⟨5, (29/80), (61/168), (5/32), (871992011/5000000000), (9617839387/5000000000), (-34296875000/100987313553), 2⟩],
   [⟨5, (29/80), (61/168), (3/16), (2061438753/10000000000), (9617839387/5000000000), (-32656250000/100987313553), 2⟩],
   (-100118350770183593750/102424503633657627021)⟩

theorem checked5 : input5.check 16 strip304Cell5 strip304Box0.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(53/64),
   [1],
   [⟨6, (38/105), (61/168), (-13/16), (-2030038877/2500000000), (9617839387/5000000000), (-32656250000/100987313553), 3⟩],
   [⟨6, (38/105), (61/168), (-3/4), (-7506057151/10000000000), (9617839387/5000000000), (-29375000000/100987313553), 2⟩],
   (-64397721392771484375/74238720686464486928)⟩

theorem checked6 : input6.check 16 strip304Cell6 strip304Box0.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(53/64),
   [1],
   [⟨6, (38/105), (61/168), (-3/4), (-7506057151/10000000000), (9617839387/5000000000), (-29375000000/100987313553), 2⟩],
   [⟨6, (38/105), (61/168), (-1/2), (-4997482629/10000000000), (9617839387/5000000000), (-16250000000/100987313553), 2⟩],
   (-41533053483058593750/88158480815176578227)⟩

theorem checked7 : input7.check 16 strip304Cell7 strip304Box0.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨6, (38/105), (61/168), (-1/2), (-4997482629/10000000000), (9617839387/5000000000), (-16250000000/100987313553), 2⟩],
   [⟨6, (38/105), (61/168), 0, (67856443/5000000000), (9617839387/5000000000), (20000000000000000000000/201974627148050493656787), 2⟩],
   (11926383403074275107/36251378240960000000)⟩

theorem checked8 : input8.check 16 strip304Cell8 strip304Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip304Box0.domain 16)
  | 0 => some ⟨strip304Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip304Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip304Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip304Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip304Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip304Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip304Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip304Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip304Cell8, input8.certify checked8⟩
  | _ => none

theorem covers0 : strip304Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip304
