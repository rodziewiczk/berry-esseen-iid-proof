module

public import Step15.CountPlacement.Strip240

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip240

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input4 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨4, (2/7), (241/840), (-1/2), (-2305374011/5000000000), (17518151423/10000000000), (-56250000000000000000000/122627059938179748574903), 3⟩],
   [⟨4, (2/7), (241/840), 0, (2559881/125000000), (17518151423/10000000000), (-21250000000000000000000/122627059938179748574903), 2⟩],
   (-13582015169845350741072735735892670649000976917477/21307927749988570000000000000000000000000000000000)⟩

theorem checked4 : input4.check 15 strip240Cell4 strip240Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip240Box1.domain 15)
  | 4 => some ⟨strip240Cell4, input4.certify checked4⟩
  | _ => none

theorem covers1 : strip240Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip240
