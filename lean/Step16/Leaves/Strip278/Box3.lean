module

public import Step16.CountPlacement.Strip278

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip278

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input37 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨5, (139/420), (557/1680), 0, 0, (9415387307/5000000000), (-16000000000/98861566713), 2⟩, ⟨5, (557/1680), (93/280), 0, 0, (4709819313/2500000000), (-31250000/187322359), 2⟩],
   [⟨5, (139/420), (93/280), (1/2), (201731509/400000000), (4709819313/2500000000), (13000000000000000000000/131874940764032968735191), 2⟩],
   (4503148125000/11487153041671)⟩

theorem checked37 : input37.check 16 strip278Cell37 strip278Box3.domain := by decide +kernel

def input38 : CountLeafInput :=
  ⟨(23/32),
   [(3/2)],
   [⟨6, (139/420), (93/280), (-1/2), (-4438859971/10000000000), (4709819313/2500000000), (13000000000000000000000/131874940764032968735191), 2⟩],
   [⟨6, (139/420), (93/280), 0, (198755887/2000000000), (4709819313/2500000000), (16000000000000000000000/43958313588010989578397), 3⟩],
   (1952567825080756480443/1837944486667360000000)⟩

theorem checked38 : input38.check 16 strip278Cell38 strip278Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip278Box3.domain 16)
  | 37 => some ⟨strip278Cell37, input37.certify checked37⟩
  | 38 => some ⟨strip278Cell38, input38.certify checked38⟩
  | _ => none

theorem covers3 : strip278Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step16.Leaves.Strip278
