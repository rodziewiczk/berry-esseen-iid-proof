module

public import Step15.CountPlacement.Strip233

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip233

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input19 : CountLeafInput :=
  ⟨(21/32),
   [(5/4)],
   [⟨5, (233/840), (39/140), (-3/4), (-6660006617/10000000000), (17362433057/10000000000), (156250000000000000000/3798032231535495137037), 2⟩],
   [⟨5, (233/840), (39/140), (-1/2), (-460137111/1250000000), (17362433057/10000000000), (78125000000000000000/422003581281721681893), 2⟩],
   (4548030000000/6030430726787)⟩

theorem checked19 : input19.check 15 strip233Cell19 strip233Box4.domain := by decide +kernel

def input20 : CountLeafInput :=
  ⟨(21/32),
   [(3/2)],
   [⟨5, (233/840), (39/140), (-1/2), (-460137111/1250000000), (17362433057/10000000000), (78125000000000000000/422003581281721681893), 2⟩],
   [⟨5, (233/840), (39/140), 0, (79059409/400000000), (17362433057/10000000000), (1796875000000000000000/3798032231535495137037), 3⟩],
   (61000531172091173439/37690192042418750000)⟩

theorem checked20 : input20.check 15 strip233Cell20 strip233Box4.domain := by decide +kernel

def lookup4 : ℕ → Option (CertifiedRectangle strip233Box4.domain 15)
  | 19 => some ⟨strip233Cell19, input19.certify checked19⟩
  | 20 => some ⟨strip233Cell20, input20.certify checked20⟩
  | _ => none

theorem covers4 : strip233Box4.checkLeaves lookup4 := by decide +kernel

end Sharp.Step15.Leaves.Strip233
