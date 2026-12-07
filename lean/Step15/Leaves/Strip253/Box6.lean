module

public import Step15.CountPlacement.Strip253

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip253

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input62 : CountLeafInput :=
  ⟨(47/64),
   [(5/4)],
   [⟨5, (253/840), (127/420), (-3/4), (-3598252547/5000000000), (17788200247/10000000000), (-10000000000000000000000/62258700859402182273873), 2⟩],
   [⟨5, (253/840), (127/420), (-1/2), (-1124316343/2500000000), (17788200247/10000000000), (-1250000000000000000000/62258700859402182273873), 2⟩],
   (-5335130728020559104898883022824197355880843273/31531325666192449882812500000000000000000000000)⟩

theorem checked62 : input62.check 15 strip253Cell62 strip253Box6.domain := by decide +kernel

def lookup6 : ℕ → Option (CertifiedRectangle strip253Box6.domain 15)
  | 62 => some ⟨strip253Cell62, input62.certify checked62⟩
  | _ => none

theorem covers6 : strip253Box6.checkLeaves lookup6 := by decide +kernel

end Sharp.Step15.Leaves.Strip253
