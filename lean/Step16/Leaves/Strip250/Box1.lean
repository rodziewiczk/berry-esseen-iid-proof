module

public import Step16.CountPlacement.Strip250

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip250

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input11 : CountLeafInput :=
  ⟨(51/64),
   [1],
   [⟨5, (25/84), (251/840), (-5/8), (-5987008201/10000000000), (9154723203/5000000000), (-21312500000/96124593621), 2⟩],
   [⟨5, (25/84), (251/840), (-1/2), (-2354495783/5000000000), (9154723203/5000000000), (-14750000000/96124593621), 2⟩],
   (-173454148505627653913438922832100001/358541192728895952148437500000000000)⟩

theorem checked11 : input11.check 16 strip250Cell11 strip250Box1.domain := by decide +kernel

def input12 : CountLeafInput :=
  ⟨(51/64),
   [1],
   [⟨5, (25/84), (251/840), (-1/2), (-2354495783/5000000000), (9154723203/5000000000), (-14750000000/96124593621), 2⟩],
   [⟨5, (25/84), (251/840), (-3/8), (-13349693/39062500), (9154723203/5000000000), (-8187500000/96124593621), 2⟩],
   (-317357168940000/1244563326625049)⟩

theorem checked12 : input12.check 16 strip250Cell12 strip250Box1.domain := by decide +kernel

def input13 : CountLeafInput :=
  ⟨(51/64),
   [1],
   [⟨5, (25/84), (251/840), (-3/8), (-13349693/39062500), (9154723203/5000000000), (-8187500000/96124593621), 2⟩],
   [⟨5, (25/84), (251/840), (-5/16), (-553717529/2000000000), (9154723203/5000000000), (-4906250000/96124593621), 2⟩],
   (-10260198542671875/73429236270877891)⟩

theorem checked13 : input13.check 16 strip250Cell13 strip250Box1.domain := by decide +kernel

def input14 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨5, (25/84), (251/840), (-5/16), (-553717529/2000000000), (9154723203/5000000000), (-4906250000/96124593621), 2⟩],
   [⟨5, (25/84), (251/840), (-1/4), (-264815297/1250000000), (9154723203/5000000000), (-1625000000/96124593621), 2⟩],
   (-1645471127986875/73429236270877891)⟩

theorem checked14 : input14.check 16 strip250Cell14 strip250Box1.domain := by decide +kernel

def input15 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨5, (25/84), (251/840), (-1/4), (-264815297/1250000000), (9154723203/5000000000), (-1625000000/96124593621), 2⟩],
   [⟨5, (25/84), (251/840), 0, (477302873/10000000000), (9154723203/5000000000), (23000000000000000000000/192249187284048062296821), 2⟩],
   (2145467288695500063/6021306323125000000)⟩

theorem checked15 : input15.check 16 strip250Cell15 strip250Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip250Box1.domain 16)
  | 11 => some ⟨strip250Cell11, input11.certify checked11⟩
  | 12 => some ⟨strip250Cell12, input12.certify checked12⟩
  | 13 => some ⟨strip250Cell13, input13.certify checked13⟩
  | 14 => some ⟨strip250Cell14, input14.certify checked14⟩
  | 15 => some ⟨strip250Cell15, input15.certify checked15⟩
  | _ => none

theorem covers1 : strip250Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip250
