module

public import Seventeen.CountPlacement.Strip237

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip237

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input4 : CountLeafInput :=
  ⟨(51/64),
   [(5/4)],
   [⟨5, (79/280), (17/60), (-3/4), (-112052677/156250000), (18579409153/10000000000), (-17000000000000000000000/55738227449978528723961), 2⟩],
   [⟨5, (79/280), (17/60), (-1/2), (-4654353849/10000000000), (18579409153/10000000000), (-500000000000000000000/2933590918419922564419), 2⟩],
   (-951996062897714099747674157830246751/1638515857673668415312500000000000000)⟩

theorem checked4 : input4.check 17 strip237Cell4 strip237Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(51/64),
   [1],
   [⟨5, (79/280), (17/60), (-1/2), (-4654353849/10000000000), (18579409153/10000000000), (-500000000000000000000/2933590918419922564419), 2⟩],
   [⟨5, (79/280), (17/60), (-1/4), (-20790333/100000000), (18579409153/10000000000), (-2000000000000000000000/55738227449978528723961), 2⟩],
   (-12933724977062500000/141567770103004951083)⟩

theorem checked5 : input5.check 17 strip237Cell5 strip237Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨5, (79/280), (17/60), (-1/4), (-20790333/100000000), (18579409153/10000000000), (-2000000000000000000000/55738227449978528723961), 2⟩],
   [⟨5, (79/280), (17/60), 0, (254077611/5000000000), (18579409153/10000000000), (62500000000000000000/633388948435924592121), 2⟩],
   (33198744556771857/94227651557187500)⟩

theorem checked6 : input6.check 17 strip237Cell6 strip237Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip237Box1.domain 17)
  | 4 => some ⟨strip237Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip237Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip237Cell6, input6.certify checked6⟩
  | _ => none

theorem covers1 : strip237Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip237
