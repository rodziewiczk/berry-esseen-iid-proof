module

public import Step15.CountPlacement.Strip330

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip330

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input4 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨6, (11/28), (331/840), 0, (2822117/5000000000), (4731286423/2500000000), (97656250000000000000/2069937810072271082349), 2⟩],
   [⟨6, (11/28), (331/840), (1/2), (5017490043/10000000000), (4731286423/2500000000), (214843750000000000000/689979270024090360783), 3⟩],
   (2904640657125529581/3805337112775000000)⟩

theorem checked4 : input4.check 15 strip330Cell4 strip330Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip330Box2.domain 15)
  | 4 => some ⟨strip330Cell4, input4.certify checked4⟩
  | _ => none

theorem covers2 : strip330Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip330
