module

public import Step15.CountPlacement.Strip327

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip327

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(69/64),
   [],
   [⟨5, (109/280), (41/105), 0, (94775857/10000000000), (9447311823/5000000000), (-60000000000000000000000/132262365506053847591303), 3⟩],
   [⟨5, (109/280), (41/105), (1/2), (5255456213/10000000000), (9447311823/5000000000), (-25000000000000000000000/132262365506053847591303), 2⟩],
   (-3660809893365614145227385578941336485361435608667/6247340438637158862500000000000000000000000000000)⟩

theorem checked0 : input0.check 15 strip327Cell0 strip327Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip327Box0.domain 15)
  | 0 => some ⟨strip327Cell0, input0.certify checked0⟩
  | _ => none

theorem covers0 : strip327Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip327
