module

public import Step15.CountPlacement.Strip364

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip364

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(25/32),
   [1],
   [⟨7, (13/30), (73/168), (-1/2), (-4902057677/10000000000), (19198158837/10000000000), (-19531250000000000000/2099798622414110152311), 2⟩],
   [⟨7, (13/30), (73/168), 0, (336916189/10000000000), (19198158837/10000000000), (117187500000000000000/466621916186279971439), 3⟩],
   (13145666429550152799/21902674620580000000)⟩

theorem checked2 : input2.check 15 strip364Cell2 strip364Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip364Box1.domain 15)
  | 2 => some ⟨strip364Cell2, input2.certify checked2⟩
  | _ => none

theorem covers1 : strip364Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip364
