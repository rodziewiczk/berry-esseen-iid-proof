module

public import Step15.CountPlacement.Strip300

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip300

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input20 : CountLeafInput :=
  ⟨(23/32),
   [(3/2)],
   [⟨6, (5/14), (43/120), (-1/2), (-4604838499/10000000000), (18571371337/10000000000), (39062500000000000000/580355354366585214309), 2⟩],
   [⟨6, (5/14), (43/120), 0, (195184907/2500000000), (18571371337/10000000000), (195312500000000000000/580355354366585214309), 3⟩],
   (565477461366949117/598946779625000000)⟩

theorem checked20 : input20.check 15 strip300Cell20 strip300Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip300Box3.domain 15)
  | 20 => some ⟨strip300Cell20, input20.certify checked20⟩
  | _ => none

theorem covers3 : strip300Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step15.Leaves.Strip300
