module

public import Step16.CountPlacement.Strip225

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip225

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input81 : CountLeafInput :=
  ⟨(11/16),
   [(5/4)],
   [⟨5, (15/56), (113/420), (-5/8), (-669871001/1250000000), (8869295299/5000000000), (295000000000000000000/7450208052001862552013), 2⟩],
   [⟨5, (15/56), (113/420), (-1/2), (-245167243/625000000), (8869295299/5000000000), (820000000000000000000/7450208052001862552013), 2⟩],
   (89364800000/181565524097)⟩

theorem checked81 : input81.check 16 strip225Cell81 strip225Box7.domain := by decide +kernel

def input82 : CountLeafInput :=
  ⟨(11/16),
   [(3/2)],
   [⟨5, (15/56), (113/420), (-1/2), (-245167243/625000000), (8869295299/5000000000), (820000000000000000000/7450208052001862552013), 2⟩],
   [⟨5, (15/56), (113/420), (-1/4), (-545142357/5000000000), (8869295299/5000000000), (1870000000000000000000/7450208052001862552013), 3⟩],
   (580871200000/544696572291)⟩

theorem checked82 : input82.check 16 strip225Cell82 strip225Box7.domain := by decide +kernel

def input83 : CountLeafInput :=
  ⟨(11/16),
   [2],
   [⟨5, (15/56), (113/420), (-1/4), (-545142357/5000000000), (8869295299/5000000000), (1870000000000000000000/7450208052001862552013), 3⟩],
   [⟨5, (15/56), (113/420), 0, (327362957/2000000000), (8869295299/5000000000), (2920000000000000000000/7450208052001862552013), 3⟩],
   (89315258799924875221/56739226280312500000)⟩

theorem checked83 : input83.check 16 strip225Cell83 strip225Box7.domain := by decide +kernel

def lookup7 : ℕ → Option (CertifiedRectangle strip225Box7.domain 16)
  | 81 => some ⟨strip225Cell81, input81.certify checked81⟩
  | 82 => some ⟨strip225Cell82, input82.certify checked82⟩
  | 83 => some ⟨strip225Cell83, input83.certify checked83⟩
  | _ => none

theorem covers7 : strip225Box7.checkLeaves lookup7 := by decide +kernel

end Sharp.Step16.Leaves.Strip225
