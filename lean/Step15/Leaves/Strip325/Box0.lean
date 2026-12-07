module

public import Step15.CountPlacement.Strip325

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip325

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(17/16),
   [],
   [⟨5, (65/168), (163/420), 0, (65400299/10000000000), (754947401/400000000), (-28750000000000000000000/66057897575393017991291), 3⟩],
   [⟨5, (65/168), (163/420), (1/2), (208760029/400000000), (754947401/400000000), (-11250000000000000000000/66057897575393017991291), 2⟩],
   (-2741883202963451698922040712065880373925907806777/4701990341330624875000000000000000000000000000000)⟩

theorem checked0 : input0.check 15 strip325Cell0 strip325Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip325Box0.domain 15)
  | 0 => some ⟨strip325Cell0, input0.certify checked0⟩
  | _ => none

theorem covers0 : strip325Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip325
