module

public import Seventeen.CountPlacement.Strip254

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip254

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input8 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨5, (127/420), (17/56), 0, (63585471/5000000000), (9479014819/5000000000), (-11250000000000000000000/132706207445496852116873), 2⟩],
   [⟨5, (127/420), (17/56), (1/2), (5169234729/10000000000), (9479014819/5000000000), (76293945312500000/426302321502334683), 2⟩],
   (21084507500000/28484360339649)⟩

theorem checked8 : input8.check 17 strip254Cell8 strip254Box2.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(11/16),
   [1],
   [⟨6, (127/420), (17/56), (-1/2), (-32296511/80000000), (9479014819/5000000000), (76293945312500000/426302321502334683), 2⟩],
   [⟨6, (127/420), (17/56), 0, (75265587/500000000), (9479014819/5000000000), (3585815429687500000/8099744108544358977), 3⟩],
   (22600044311396183751/18989573559766000000)⟩

theorem checked9 : input9.check 17 strip254Cell9 strip254Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip254Box2.domain 17)
  | 8 => some ⟨strip254Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip254Cell9, input9.certify checked9⟩
  | _ => none

theorem covers2 : strip254Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip254
