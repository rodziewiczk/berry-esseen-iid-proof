module

public import Step16.CountPlacement.Strip280

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip280

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input20 : CountLeafInput :=
  ⟨(23/32),
   [(3/2)],
   [⟨6, (1/3), (281/840), (-1/2), (-1126314039/2500000000), (4718237281/2500000000), (31000000000000000000000/396331931604099082982901), 2⟩],
   [⟨6, (1/3), (281/840), 0, (451455463/5000000000), (4718237281/2500000000), (136000000000000000000000/396331931604099082982901), 3⟩],
   (340416503791748973/325106566000000000)⟩

theorem checked20 : input20.check 16 strip280Cell20 strip280Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip280Box3.domain 16)
  | 20 => some ⟨strip280Cell20, input20.certify checked20⟩
  | _ => none

theorem covers3 : strip280Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step16.Leaves.Strip280
