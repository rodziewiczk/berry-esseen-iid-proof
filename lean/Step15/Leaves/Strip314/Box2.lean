module

public import Step15.CountPlacement.Strip314

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip314

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input5 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨6, (157/420), (3/8), (-1/2), (-4906340281/10000000000), (18750000001/10000000000), (-625000000000000000000/9374999998528668706337), 2⟩],
   [⟨6, (157/420), (3/8), 0, (164328743/5000000000), (18750000001/10000000000), (39062500000000000000/195312500009741270709), 3⟩],
   (138236175000000/199771628954033)⟩

theorem checked5 : input5.check 15 strip314Cell5 strip314Box2.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨6, (157/420), (3/8), 0, (164328743/5000000000), (18750000001/10000000000), (39062500000000000000/195312500009741270709), 3⟩],
   [⟨6, (157/420), (3/8), (1/2), (2642132129/5000000000), (18750000001/10000000000), (39062500000000000000/83705357147031973161), 3⟩],
   (1702259934127191561213/1997716289540330000000)⟩

theorem checked6 : input6.check 15 strip314Cell6 strip314Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip314Box2.domain 15)
  | 5 => some ⟨strip314Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip314Cell6, input6.certify checked6⟩
  | _ => none

theorem covers2 : strip314Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip314
