module

public import Step15.CountPlacement.Strip241

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip241

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨4, (241/840), (121/420), (-1/2), (-4607243753/10000000000), (17539799253/10000000000), (-57500000000000000000000/122778594757087411894157), 3⟩],
   [⟨4, (241/840), (121/420), 0, (98055911/5000000000), (17539799253/10000000000), (-22500000000000000000000/122778594757087411894157), 2⟩],
   (-2698743955545017696782495520001416247137415577857249/4196546593501851750715625000000000000000000000000000)⟩

theorem checked2 : input2.check 15 strip241Cell2 strip241Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip241Box1.domain 15)
  | 2 => some ⟨strip241Cell2, input2.certify checked2⟩
  | _ => none

theorem covers1 : strip241Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip241
