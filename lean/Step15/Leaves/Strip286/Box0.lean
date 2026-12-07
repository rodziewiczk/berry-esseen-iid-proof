module

public import Step15.CountPlacement.Strip286

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip286

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(7/8),
   [1],
   [⟨5, (143/420), (41/120), (-3/4), (-3640604719/5000000000), (3673667559/2000000000), (-350000000000000000000/734733511773612869039), 3⟩],
   [⟨5, (143/420), (41/120), (-1/2), (-4946290841/10000000000), (3673667559/2000000000), (-250000000000000000000/734733511773612869039), 2⟩],
   (-192116460604384795882509817026642903/197559701397854628332500000000000000)⟩

theorem checked0 : input0.check 15 strip286Cell0 strip286Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨5, (143/420), (41/120), (-1/2), (-4946290841/10000000000), (3673667559/2000000000), (-250000000000000000000/734733511773612869039), 2⟩],
   [⟨5, (143/420), (41/120), 0, (13331797/10000000000), (3673667559/2000000000), (-50000000000000000000/734733511773612869039), 2⟩],
   (-218027041538236544845113/361252025413219891808000)⟩

theorem checked1 : input1.check 15 strip286Cell1 strip286Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip286Box0.domain 15)
  | 0 => some ⟨strip286Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip286Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip286Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip286
