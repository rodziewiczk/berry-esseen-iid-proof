module

public import Step15.CountPlacement.Strip371

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip371

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(33/32),
   [],
   [⟨6, (53/120), (743/1680), 0, 0, (19235370247/10000000000), (-44375000000000000000000/134647591711336959450209), 2⟩, ⟨6, (743/1680), (31/70), 0, 0, (1202377269/625000000), (-7500000000000000000000/22444375685248634884781), 2⟩],
   [⟨6, (53/120), (31/70), (1/2), (5100028889/10000000000), (1202377269/625000000), (-5000000000000000000000/67333127055745904654343), 2⟩],
   (-63162088287391859465343593791909519893/325409427872709516415000000000000000000)⟩

theorem checked0 : input0.check 15 strip371Cell0 strip371Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(51/64),
   [(3/2)],
   [⟨7, (53/120), (31/70), (-1/2), (-2492753093/5000000000), (1202377269/625000000), (-5000000000000000000000/67333127055745904654343), 2⟩],
   [⟨7, (53/120), (31/70), 0, (195811541/10000000000), (1202377269/625000000), (156250000000000000000/841664088366484146309), 2⟩],
   (3042533796354013797/8816876685269000000)⟩

theorem checked1 : input1.check 15 strip371Cell1 strip371Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip371Box0.domain 15)
  | 0 => some ⟨strip371Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip371Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip371Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip371
