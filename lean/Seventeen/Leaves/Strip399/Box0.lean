module

public import Seventeen.CountPlacement.Strip399

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip399

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨8, (19/40), (10/21), (-1/2), (-5080075999/10000000000), (20592141249/10000000000), (-15625000000000000000000/54054370771444168865817), 2⟩],
   [⟨8, (19/40), (799/1680), 0, 0, (20590956581/10000000000), (-406250000000000000000/9827502003644024558397), 2⟩, ⟨8, (799/1680), (10/21), 0, 0, (20592141249/10000000000), (-2500000000000000000000/54054370771444168865817), 2⟩],
   (-137024183359860264120111221825433/1159548939186352318750000000000000)⟩

theorem checked0 : input0.check 17 strip399Cell0 strip399Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨8, (19/40), (799/1680), 0, 0, (20590956581/10000000000), (-406250000000000000000/9827502003644024558397), 2⟩, ⟨8, (799/1680), (10/21), 0, 0, (20592141249/10000000000), (-2500000000000000000000/54054370771444168865817), 2⟩],
   [⟨8, (19/40), (10/21), (1/2), (2481006793/5000000000), (20592141249/10000000000), (42500000000000000000000/216217483129121724974661), 2⟩],
   (189782707097327839/415105143565000000)⟩

theorem checked1 : input1.check 17 strip399Cell1 strip399Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip399Box0.domain 17)
  | 0 => some ⟨strip399Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip399Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip399Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip399
