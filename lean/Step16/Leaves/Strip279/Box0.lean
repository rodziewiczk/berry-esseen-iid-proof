module

public import Step16.CountPlacement.Strip279

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip279

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨5, (93/280), (1/3), (-1/2), (-4861947007/10000000000), (589255651/312500000), (-6250000000/14142135621), 3⟩],
   [⟨5, (93/280), (559/1680), 0, 0, (2355968247/1250000000), (-17000000000/98950666353), 2⟩, ⟨5, (559/1680), (1/3), 0, 0, (589255651/312500000), (-2500000000/14142135621), 2⟩],
   (-5995112150842908179499530058229370877993003/10035539666325959777832031250000000000000000)⟩

theorem checked0 : input0.check 16 strip279Cell0 strip279Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip279Box0.domain 16)
  | 0 => some ⟨strip279Cell0, input0.certify checked0⟩
  | _ => none

theorem covers0 : strip279Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip279
