module

public import Step16.CountPlacement.Strip278

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip278

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨5, (139/420), (93/280), (-1/2), (-2433427827/5000000000), (4709819313/2500000000), (-890625000/2060545949), 3⟩],
   [⟨5, (139/420), (557/1680), 0, 0, (9415387307/5000000000), (-16000000000/98861566713), 2⟩, ⟨5, (557/1680), (93/280), 0, 0, (4709819313/2500000000), (-31250000/187322359), 2⟩],
   (-98996535094185128650214918550513289769354426013/165474827729659845948242187500000000000000000000)⟩

theorem checked0 : input0.check 16 strip278Cell0 strip278Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip278Box0.domain 16)
  | 0 => some ⟨strip278Cell0, input0.certify checked0⟩
  | _ => none

theorem covers0 : strip278Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip278
