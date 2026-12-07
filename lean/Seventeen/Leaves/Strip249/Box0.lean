module

public import Seventeen.CountPlacement.Strip249

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip249

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(71/64),
   [0],
   [⟨4, (83/280), (25/84), (1/4), (3107976437/10000000000), (18851294789/10000000000), (-42500000000000000000000/98969297633699402269437), 3⟩],
   [⟨4, (83/280), (25/84), (1/2), (5710155079/10000000000), (18851294789/10000000000), (-29375000000000000000000/98969297633699402269437), 2⟩],
   (-60524140041936010566114432776264758736421/62482733163277690075390000000000000000000)⟩

theorem checked0 : input0.check 17 strip249Cell0 strip249Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨5, (83/280), (25/84), (-1/2), (-1197162271/2500000000), (18851294789/10000000000), (-29375000000000000000000/98969297633699402269437), 2⟩],
   [⟨5, (83/280), (25/84), 0, (52106231/2500000000), (18851294789/10000000000), (-3125000000000000000000/98969297633699402269437), 2⟩],
   (-20227917991827551812827993/31241366581638845037695000)⟩

theorem checked1 : input1.check 17 strip249Cell1 strip249Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip249Box0.domain 17)
  | 0 => some ⟨strip249Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip249Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip249Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip249
