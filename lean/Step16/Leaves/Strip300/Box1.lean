module

public import Step16.CountPlacement.Strip300

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip300

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input3 : CountLeafInput :=
  ⟨(13/16),
   [1],
   [⟨6, (5/14), (43/120), (-3/4), (-937373817/1250000000), (9590214921/5000000000), (-181250000/719266119), 2⟩],
   [⟨6, (5/14), (43/120), (-1/2), (-30936499/62500000), (9590214921/5000000000), (-87500000/719266119), 2⟩],
   (-330372428677099077547303628160147759/921086070388660531250000000000000000)⟩

theorem checked3 : input3.check 16 strip300Cell3 strip300Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨6, (5/14), (43/120), (-1/2), (-30936499/62500000), (9590214921/5000000000), (-87500000/719266119), 2⟩],
   [⟨6, (5/14), (43/120), 0, (45315527/2000000000), (9590214921/5000000000), (8000000000000000000000/57541289532014385322383), 2⟩],
   (17848310824664959303/53905210166250000000)⟩

theorem checked4 : input4.check 16 strip300Cell4 strip300Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip300Box1.domain 16)
  | 3 => some ⟨strip300Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip300Cell4, input4.certify checked4⟩
  | _ => none

theorem covers1 : strip300Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip300
