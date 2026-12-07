module

public import Step15.CountPlacement.Strip253

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip253

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input63 : CountLeafInput :=
  ⟨(47/64),
   [1],
   [⟨5, (253/840), (127/420), (-3/4), (-3598252547/5000000000), (17788200247/10000000000), (-10000000000000000000000/62258700859402182273873), 2⟩],
   [⟨5, (253/840), (127/420), (-1/2), (-1124316343/2500000000), (17788200247/10000000000), (-1250000000000000000000/62258700859402182273873), 2⟩],
   (-24266641750177645767856297578183153459/722878717913163648402500000000000000000)⟩

theorem checked63 : input63.check 15 strip253Cell63 strip253Box7.domain := by decide +kernel

def input64 : CountLeafInput :=
  ⟨(47/64),
   [],
   [⟨5, (253/840), (127/420), (-1/2), (-1124316343/2500000000), (17788200247/10000000000), (-1250000000000000000000/62258700859402182273873), 2⟩],
   [⟨5, (253/840), (127/420), 0, (217187341/2500000000), (17788200247/10000000000), (203125000000000000000/778233760912171238913), 3⟩],
   (162748496143518379227/425832363422613125000)⟩

theorem checked64 : input64.check 15 strip253Cell64 strip253Box7.domain := by decide +kernel

def lookup7 : ℕ → Option (CertifiedRectangle strip253Box7.domain 15)
  | 63 => some ⟨strip253Cell63, input63.certify checked63⟩
  | 64 => some ⟨strip253Cell64, input64.certify checked64⟩
  | _ => none

theorem covers7 : strip253Box7.checkLeaves lookup7 := by decide +kernel

end Sharp.Step15.Leaves.Strip253
