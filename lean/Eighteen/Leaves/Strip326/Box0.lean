module

public import Eighteen.CountPlacement.Strip326

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip326

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(35/32),
   [],
   [⟨6, (163/420), (109/280), 0, (151758003/10000000000), (323228429/156250000), (-4700000000000000000000/9653755744705065946323), 3⟩],
   [⟨6, (163/420), (109/280), (1/2), (662529971/1250000000), (323228429/156250000), (-7100000000000000000000/28961267234115197838969), 2⟩],
   (-7010023779251650364783618570444361/9016670948848501375000000000000000)⟩

theorem checked0 : input0.check 18 strip326Cell0 strip326Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨7, (163/420), (109/280), (-1/2), (-205007539/400000000), (323228429/156250000), (-7100000000000000000000/28961267234115197838969), 2⟩],
   [⟨7, (163/420), (653/1680), 0, 0, (10340434491/5000000000), (1562500000000000000/904788017962483425309), 2⟩, ⟨7, (653/1680), (109/280), 0, 0, (323228429/156250000), (-100000000000000000000/28961267234115197838969), 2⟩],
   (2513385000000/102070867411769)⟩

theorem checked1 : input1.check 18 strip326Cell1 strip326Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨7, (163/420), (653/1680), 0, 0, (10340434491/5000000000), (1562500000000000000/904788017962483425309), 2⟩, ⟨7, (653/1680), (109/280), 0, 0, (323228429/156250000), (-100000000000000000000/28961267234115197838969), 2⟩],
   [⟨7, (163/420), (109/280), (1/2), (2462285409/5000000000), (323228429/156250000), (71875000000000000000/301679867083976260803), 3⟩],
   (162909871969002100299/204141734823538000000)⟩

theorem checked2 : input2.check 18 strip326Cell2 strip326Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip326Box0.domain 18)
  | 0 => some ⟨strip326Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip326Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip326Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip326Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip326
