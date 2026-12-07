module

public import Step16.CountPlacement.Strip281

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip281

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨5, (281/840), (47/140), (-1/2), (-4850127057/10000000000), (18889582487/10000000000), (-15250000000/33056769347), 3⟩],
   [⟨5, (281/840), (563/1680), 0, 0, (18881282649/10000000000), (-9500000000/49563366951), 2⟩, ⟨5, (563/1680), (47/140), 0, 0, (18889582487/10000000000), (-6500000000/33056769347), 2⟩],
   (-12184753457909398349646627245387648792901517083/20317252589090670019531250000000000000000000000)⟩

theorem checked0 : input0.check 16 strip281Cell0 strip281Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨5, (8377184535467/25000000000000), (47/140), 0, (6252167/1000000000), (18889582487/10000000000), (-6500000000/33056769347), 2⟩],
   [⟨5, (8377184535467/25000000000000), (47/140), (1/4), (1293400049/5000000000), (18889582487/10000000000), (-2125000000/33056769347), 2⟩],
   (-267980867269288104511918035857410898936341728/421094107536666342348295060332819754414810625)⟩

theorem checked1 : input1.check 16 strip281Cell1 strip281Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip281Box0.domain 16)
  | 0 => some ⟨strip281Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip281Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip281Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip281
