module

public import Step15.CountPlacement.Strip241

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip241

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(57/64),
   [(5/4)],
   [⟨4, (241/840), (121/420), (-1/2), (-4607243753/10000000000), (17539799253/10000000000), (-57500000000000000000000/122778594757087411894157), 3⟩],
   [⟨4, (241/840), (121/420), (-1/4), (-2261049441/10000000000), (17539799253/10000000000), (-40000000000000000000000/122778594757087411894157), 2⟩],
   (-40971371638739404928252100206362870941/42523822843769681984804687500000000000)⟩

theorem checked0 : input0.check 15 strip241Cell0 strip241Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨4, (241/840), (121/420), (-1/4), (-2261049441/10000000000), (17539799253/10000000000), (-40000000000000000000000/122778594757087411894157), 2⟩],
   [⟨4, (241/840), (121/420), 0, (98055911/5000000000), (17539799253/10000000000), (-22500000000000000000000/122778594757087411894157), 2⟩],
   (-28879016512633705768393827/43544394592020154352440000)⟩

theorem checked1 : input1.check 15 strip241Cell1 strip241Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip241Box0.domain 15)
  | 0 => some ⟨strip241Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip241Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip241Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip241
