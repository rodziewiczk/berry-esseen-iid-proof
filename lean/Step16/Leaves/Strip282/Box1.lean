module

public import Step16.CountPlacement.Strip282

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip282

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨5, (47/140), (113/336), 0, 0, (9448924341/5000000000), (-2000000000/9921370557), 2⟩, ⟨5, (113/336), (283/840), 0, 0, (18906081279/10000000000), (-20500000000/99256926699), 2⟩],
   [⟨5, (47/140), (283/840), (1/8), (30524331/250000000), (18906081279/10000000000), (-13937500000/99256926699), 2⟩],
   (-247915306159877310892753318188933933/576004985887244551136000000000000000)⟩

theorem checked2 : input2.check 16 strip282Cell2 strip282Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨5, (47/140), (283/840), (1/8), (30524331/250000000), (18906081279/10000000000), (-13937500000/99256926699), 2⟩],
   [⟨5, (47/140), (283/840), (3/16), (46327363/250000000), (18906081279/10000000000), (-10656250000/99256926699), 2⟩],
   (-46681473515482421875/144001246471811137784)⟩

theorem checked3 : input3.check 16 strip282Cell3 strip282Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(15/16),
   [(-1/4), (10983/8192)],
   [⟨5, (47/140), (283/840), (3/16), (46327363/250000000), (18906081279/10000000000), (-10656250000/99256926699), 2⟩],
   [⟨5, (47/140), (283/840), (1/4), (124373153/500000000), (18906081279/10000000000), (-7375000000/99256926699), 2⟩],
   (-998275444701171875/4645201499090681864)⟩

theorem checked4 : input4.check 16 strip282Cell4 strip282Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(15/16),
   [0],
   [⟨5, (47/140), (283/840), (1/4), (124373153/500000000), (18906081279/10000000000), (-7375000000/99256926699), 2⟩],
   [⟨5, (47/140), (283/840), (1/2), (1258400243/2500000000), (18906081279/10000000000), (8984375000000000000/155088948000038772237), 2⟩],
   (1675590000000/6880530419797)⟩

theorem checked5 : input5.check 16 strip282Cell5 strip282Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(47/64),
   [(3/2)],
   [⟨6, (47/140), (283/840), (-1/2), (-1141803993/2500000000), (18906081279/10000000000), (8984375000000000000/155088948000038772237), 2⟩],
   [⟨6, (47/140), (283/840), 0, (408345977/5000000000), (18906081279/10000000000), (50000000000000000000/155088948000038772237), 3⟩],
   (8702864377721000893/25801989074238750000)⟩

theorem checked6 : input6.check 16 strip282Cell6 strip282Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip282Box1.domain 16)
  | 2 => some ⟨strip282Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip282Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip282Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip282Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip282Cell6, input6.certify checked6⟩
  | _ => none

theorem covers1 : strip282Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip282
