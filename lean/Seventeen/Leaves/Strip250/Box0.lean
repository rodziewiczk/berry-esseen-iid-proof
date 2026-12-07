module

public import Seventeen.CountPlacement.Strip250

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip250

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(71/64),
   [0],
   [⟨4, (25/84), (251/840), (1/4), (97885459/312500000), (18872945369/10000000000), (-174250000000000000000000/396331852718893092389157), 3⟩],
   [⟨4, (25/84), (251/840), (1/2), (5737238311/10000000000), (18872945369/10000000000), (-121750000000000000000000/396331852718893092389157), 2⟩],
   (-885117668330947135203603615540246658191/883591672531121290703125000000000000000)⟩

theorem checked0 : input0.check 17 strip250Cell0 strip250Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨5, (25/84), (251/840), (-1/2), (-4794251701/10000000000), (18872945369/10000000000), (-121750000000000000000000/396331852718893092389157), 2⟩],
   [⟨5, (25/84), (251/840), 0, (95114327/5000000000), (18872945369/10000000000), (-16750000000000000000000/396331852718893092389157), 2⟩],
   (-3638123062971208645639877127/5654986704199176260500000000)⟩

theorem checked1 : input1.check 17 strip250Cell1 strip250Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip250Box0.domain 17)
  | 0 => some ⟨strip250Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip250Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip250Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip250
