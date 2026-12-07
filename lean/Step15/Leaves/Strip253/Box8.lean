module

public import Step15.CountPlacement.Strip253

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip253

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input65 : CountLeafInput :=
  ⟨(47/64),
   [],
   [⟨5, (253/840), (127/420), (-1/2), (-1124316343/2500000000), (17788200247/10000000000), (-1250000000000000000000/62258700859402182273873), 2⟩],
   [⟨5, (253/840), (127/420), 0, (217187341/2500000000), (17788200247/10000000000), (203125000000000000000/778233760912171238913), 3⟩],
   (678613950000000/681331781476181)⟩

theorem checked65 : input65.check 15 strip253Cell65 strip253Box8.domain := by decide +kernel

def input66 : CountLeafInput :=
  ⟨(47/64),
   [],
   [⟨5, (253/840), (127/420), 0, (217187341/2500000000), (17788200247/10000000000), (203125000000000000000/778233760912171238913), 3⟩],
   [⟨5, (253/840), (127/420), (1/2), (365401101/625000000), (17788200247/10000000000), (46875000000000000000/86470417879130137657), 4⟩],
   (15921654701311564947/10645809085565328125)⟩

theorem checked66 : input66.check 15 strip253Cell66 strip253Box8.domain := by decide +kernel

def lookup8 : ℕ → Option (CertifiedRectangle strip253Box8.domain 15)
  | 65 => some ⟨strip253Cell65, input65.certify checked65⟩
  | 66 => some ⟨strip253Cell66, input66.certify checked66⟩
  | _ => none

theorem covers8 : strip253Box8.checkLeaves lookup8 := by decide +kernel

end Sharp.Step15.Leaves.Strip253
