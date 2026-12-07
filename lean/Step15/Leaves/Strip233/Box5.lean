module

public import Step15.CountPlacement.Strip233

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip233

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input21 : CountLeafInput :=
  ⟨(21/32),
   [(3/2)],
   [⟨5, (233/840), (39/140), (-11/16), (-2955604773/5000000000), (17362433057/10000000000), (97656250000000000000/1266010743845165045679), 2⟩],
   [⟨5, (233/840), (39/140), (-5/8), (-2582244283/5000000000), (17362433057/10000000000), (429687500000000000000/3798032231535495137037), 2⟩],
   (2872440000000/6030430726787)⟩

theorem checked21 : input21.check 15 strip233Cell21 strip233Box5.domain := by decide +kernel

def input22 : CountLeafInput :=
  ⟨(21/32),
   [1],
   [⟨5, (233/840), (39/140), (-5/8), (-2582244283/5000000000), (17362433057/10000000000), (429687500000000000000/3798032231535495137037), 2⟩],
   [⟨5, (233/840), (39/140), (-1/2), (-460137111/1250000000), (17362433057/10000000000), (78125000000000000000/422003581281721681893), 2⟩],
   (4548030000000/6030430726787)⟩

theorem checked22 : input22.check 15 strip233Cell22 strip233Box5.domain := by decide +kernel

def input23 : CountLeafInput :=
  ⟨(21/32),
   [(7/4)],
   [⟨5, (233/840), (39/140), (-1/2), (-460137111/1250000000), (17362433057/10000000000), (78125000000000000000/422003581281721681893), 2⟩],
   [⟨5, (233/840), (39/140), 0, (79059409/400000000), (17362433057/10000000000), (1796875000000000000000/3798032231535495137037), 3⟩],
   (122527301270502187521/75380384084837500000)⟩

theorem checked23 : input23.check 15 strip233Cell23 strip233Box5.domain := by decide +kernel

def lookup5 : ℕ → Option (CertifiedRectangle strip233Box5.domain 15)
  | 21 => some ⟨strip233Cell21, input21.certify checked21⟩
  | 22 => some ⟨strip233Cell22, input22.certify checked22⟩
  | 23 => some ⟨strip233Cell23, input23.certify checked23⟩
  | _ => none

theorem covers5 : strip233Box5.checkLeaves lookup5 := by decide +kernel

end Sharp.Step15.Leaves.Strip233
