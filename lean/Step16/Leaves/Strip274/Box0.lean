module

public import Step16.CountPlacement.Strip274

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip274

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(75/64),
   [0],
   [⟨4, (137/420), (55/168), (1/4), (827155607/2500000000), (1877030269/1000000000), (-6484375000/12318011139), 3⟩],
   [⟨4, (137/420), (55/168), (1/2), (238238849/400000000), (1877030269/1000000000), (-4843750000/12318011139), 3⟩],
   (-102640913839490587175680017078559797/85249980265751873168281250000000000)⟩

theorem checked0 : input0.check 16 strip274Cell0 strip274Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨5, (137/420), (55/168), (-1/2), (-487969401/1000000000), (1877030269/1000000000), (-4843750000/12318011139), 3⟩],
   [⟨5, (137/420), (55/168), 0, (12659893/10000000000), (1877030269/1000000000), (-1562500000/12318011139), 2⟩],
   (-2059201972036716596360271/3409999210630074926731250)⟩

theorem checked1 : input1.check 16 strip274Cell1 strip274Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip274Box0.domain 16)
  | 0 => some ⟨strip274Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip274Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip274Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip274
