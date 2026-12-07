module

public import Step16.CountPlacement.Strip280

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip280

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨5, (1/3), (281/840), (-1/2), (-121409231/250000000), (4718237281/2500000000), (-279687500/619268643), 3⟩],
   [⟨5, (1/3), (187/560), 0, 0, (18864581867/10000000000), (-3000000000/16506509131), 2⟩, ⟨5, (187/560), (281/840), 0, 0, (4718237281/2500000000), (-115625000/619268643), 2⟩],
   (-46963051432643397979655109415009954550221698760910199/78241213866286959500000000000000000000000000000000000)⟩

theorem checked0 : input0.check 16 strip280Cell0 strip280Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip280Box0.domain 16)
  | 0 => some ⟨strip280Cell0, input0.certify checked0⟩
  | _ => none

theorem covers0 : strip280Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip280
