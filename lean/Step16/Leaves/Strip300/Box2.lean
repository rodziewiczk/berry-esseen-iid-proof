module

public import Step16.CountPlacement.Strip300

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip300

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input5 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨6, (5/14), (43/120), (-1/2), (-30936499/62500000), (9590214921/5000000000), (-87500000/719266119), 2⟩],
   [⟨6, (5/14), (43/120), 0, (45315527/2000000000), (9590214921/5000000000), (8000000000000000000000/57541289532014385322383), 2⟩],
   (22341200000/43124168133)⟩

theorem checked5 : input5.check 16 strip300Cell5 strip300Box2.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨6, (5/14), (43/120), 0, (45315527/2000000000), (9590214921/5000000000), (8000000000000000000000/57541289532014385322383), 2⟩],
   [⟨6, (5/14), (43/120), (1/2), (5212940597/10000000000), (9590214921/5000000000), (23000000000000000000000/57541289532014385322383), 3⟩],
   (32706722841080212463/35936806777500000000)⟩

theorem checked6 : input6.check 16 strip300Cell6 strip300Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip300Box2.domain 16)
  | 5 => some ⟨strip300Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip300Cell6, input6.certify checked6⟩
  | _ => none

theorem covers2 : strip300Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip300
