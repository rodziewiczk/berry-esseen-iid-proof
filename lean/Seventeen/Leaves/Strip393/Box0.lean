module

public import Seventeen.CountPlacement.Strip393

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip393

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨8, (131/280), (197/420), (-1/2), (-5092740491/10000000000), (20575988803/10000000000), (-1554687500000000000000/6751496324527317286077), 2⟩],
   [⟨8, (131/280), (787/1680), 0, 0, (321475811/156250000), (3812500000000000000000/216031745021603477743917), 2⟩, ⟨8, (787/1680), (197/420), 0, 0, (20575988803/10000000000), (550000000000000000000/43209576485643832306329), 2⟩],
   (726089000000/9739312806073)⟩

theorem checked0 : input0.check 17 strip393Cell0 strip393Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨8, (131/280), (787/1680), 0, 0, (321475811/156250000), (3812500000000000000000/216031745021603477743917), 2⟩, ⟨8, (787/1680), (197/420), 0, 0, (20575988803/10000000000), (550000000000000000000/43209576485643832306329), 2⟩],
   [⟨8, (131/280), (197/420), (1/2), (2479891259/5000000000), (20575988803/10000000000), (11050000000000000000000/43209576485643832306329), 3⟩],
   (369246480234336824/760883812974453125)⟩

theorem checked1 : input1.check 17 strip393Cell1 strip393Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip393Box0.domain 17)
  | 0 => some ⟨strip393Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip393Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip393Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip393
