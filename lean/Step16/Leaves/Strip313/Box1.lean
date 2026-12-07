module

public import Step16.CountPlacement.Strip313

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip313

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input4 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨6, (313/840), (209/560), 0, 0, (19346333303/10000000000), (1000000000000000000000/67712166564016928041641), 2⟩, ⟨6, (209/560), (157/420), 0, 0, (3870511811/2000000000), (1000000000000000000000/101600935044025400233761), 2⟩],
   [⟨6, (313/840), (157/420), (1/2), (5004488501/10000000000), (3870511811/2000000000), (27250000000000000000000/101600935044025400233761), 3⟩],
   (344476516293415209123/398770614318079000000)⟩

theorem checked4 : input4.check 16 strip313Cell4 strip313Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip313Box1.domain 16)
  | 4 => some ⟨strip313Cell4, input4.certify checked4⟩
  | _ => none

theorem covers1 : strip313Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip313
