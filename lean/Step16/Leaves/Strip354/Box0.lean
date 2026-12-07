module

public import Step16.CountPlacement.Strip354

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip354

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨6, (59/140), (709/1680), 0, 0, (19755291493/10000000000), (-39500000000/103715280333), 2⟩, ⟨6, (709/1680), (71/168), 0, 0, (19759035937/10000000000), (-5000000000/12966867333), 2⟩],
   [⟨6, (59/140), (71/168), (1/2), (160367869/312500000), (19759035937/10000000000), (-1718750000/12966867333), 2⟩],
   (-1518943468651147855299250511416576467/4007590196280129078125000000000000000)⟩

theorem checked0 : input0.check 16 strip354Cell0 strip354Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨7, (59/140), (71/168), (-1/2), (-5068280313/10000000000), (19759035937/10000000000), (-1718750000/12966867333), 2⟩],
   [⟨7, (59/140), (71/168), 0, (7889889/1250000000), (19759035937/10000000000), (10000000000000000000000/82987950948020746987737), 2⟩],
   (1117060000000/2622013966179)⟩

theorem checked1 : input1.check 16 strip354Cell1 strip354Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨7, (59/140), (71/168), 0, (7889889/1250000000), (19759035937/10000000000), (10000000000000000000000/82987950948020746987737), 2⟩],
   [⟨7, (59/140), (71/168), (1/2), (2517640863/5000000000), (19759035937/10000000000), (31000000000000000000000/82987950948020746987737), 3⟩],
   (675829796503410241/983255237317125000)⟩

theorem checked2 : input2.check 16 strip354Cell2 strip354Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip354Box0.domain 16)
  | 0 => some ⟨strip354Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip354Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip354Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip354Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip354
