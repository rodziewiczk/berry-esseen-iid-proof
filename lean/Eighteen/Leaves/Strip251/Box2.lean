module

public import Eighteen.CountPlacement.Strip251

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip251

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input11 : CountLeafInput :=
  ⟨(3/4),
   [(3/2)],
   [⟨6, (251/840), (3/10), (-1/2), (-1108537087/2500000000), (1215138881/625000000), (2500000000000000000/48605555238535528871), 2⟩],
   [⟨6, (251/840), (3/10), 0, (191204589/2000000000), (1215138881/625000000), (15000000000000000000/48605555238535528871), 3⟩],
   (196257060002141108271/169178140432559750000)⟩

theorem checked11 : input11.check 18 strip251Cell11 strip251Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip251Box2.domain 18)
  | 11 => some ⟨strip251Cell11, input11.certify checked11⟩
  | _ => none

theorem covers2 : strip251Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip251
