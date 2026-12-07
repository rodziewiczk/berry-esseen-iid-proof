module

public import Step15.CountPlacement.Strip281

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip281

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(27/32),
   [1],
   [⟨5, (281/840), (47/140), (-3/4), (-114267331/156250000), (9144879799/5000000000), (-55000000000000000000000/128028317160337046316829), 3⟩],
   [⟨5, (281/840), (47/140), (-1/2), (-30815487/62500000), (9144879799/5000000000), (-37500000000000000000000/128028317160337046316829), 2⟩],
   (-907246285447426122143959344442789550733/1087144286370732786868750000000000000000)⟩

theorem checked0 : input0.check 15 strip281Cell0 strip281Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨5, (281/840), (47/140), (-1/2), (-30815487/62500000), (9144879799/5000000000), (-37500000000000000000000/128028317160337046316829), 2⟩],
   [⟨5, (281/840), (47/140), 0, (16511111/2000000000), (9144879799/5000000000), (-2500000000000000000000/128028317160337046316829), 2⟩],
   (-238292744552531044614/386884087676417361875)⟩

theorem checked1 : input1.check 15 strip281Cell1 strip281Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip281Box0.domain 15)
  | 0 => some ⟨strip281Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip281Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip281Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip281
