module

public import Step15.CountPlacement.Strip321

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip321

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(67/64),
   [(-1/4), (331/256)],
   [⟨5, (107/280), (23/60), 0, (902027/625000000), (75321533/40000000), (-468750000000000000000/1176898952964255956621), 3⟩],
   [⟨5, (107/280), (23/60), (1/2), (2577206643/5000000000), (75321533/40000000), (-156250000000000000000/1176898952964255956621), 2⟩],
   (-14860934833836168813093894880068406185843757481079/25983838246237805471875000000000000000000000000000)⟩

theorem checked0 : input0.check 15 strip321Cell0 strip321Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip321Box0.domain 15)
  | 0 => some ⟨strip321Cell0, input0.certify checked0⟩
  | _ => none

theorem covers0 : strip321Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip321
