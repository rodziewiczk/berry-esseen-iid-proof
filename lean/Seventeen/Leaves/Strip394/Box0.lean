module

public import Seventeen.CountPlacement.Strip394

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip394

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨8, (197/420), (79/168), (-1/2), (-1018340993/2000000000), (20578974449/10000000000), (-10375000000000000000000/43215846337741767255951), 2⟩],
   [⟨8, (197/420), (263/560), 0, 0, (4115499263/2000000000), (62500000000000000000/8002359678951948877917), 2⟩, ⟨8, (263/560), (79/168), 0, 0, (20578974449/10000000000), (625000000000000000000/216079231732053852260259), 2⟩],
   (13090546875/311411527081)⟩

theorem checked0 : input0.check 17 strip394Cell0 strip394Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨8, (197/420), (263/560), 0, 0, (4115499263/2000000000), (62500000000000000000/8002359678951948877917), 2⟩, ⟨8, (263/560), (79/168), 0, 0, (20578974449/10000000000), (625000000000000000000/216079231732053852260259), 2⟩],
   [⟨8, (197/420), (79/168), (1/2), (4958880329/10000000000), (20578974449/10000000000), (3125000000000000000000/12710543043061991309427), 3⟩],
   (598710235500451557/1245646108324000000)⟩

theorem checked1 : input1.check 17 strip394Cell1 strip394Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip394Box0.domain 17)
  | 0 => some ⟨strip394Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip394Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip394Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip394
