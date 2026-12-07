module

public import Step16.CountPlacement.Strip276

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip276

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨5, (23/70), (277/840), (-1/2), (-487464521/1000000000), (18805062763/10000000000), (-4075000000/9872657949), 3⟩],
   [⟨5, (23/70), (79/240), 0, 0, (1879642401/1000000000), (-1000000000/7048659003), 2⟩, ⟨5, (79/240), (277/840), 0, 0, (18805062763/10000000000), (-50000000/340436481), 2⟩],
   (-1875232122948089400012058566288144429104084476221/3125175471083081961718750000000000000000000000000)⟩

theorem checked0 : input0.check 16 strip276Cell0 strip276Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip276Box0.domain 16)
  | 0 => some ⟨strip276Cell0, input0.certify checked0⟩
  | _ => none

theorem covers0 : strip276Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip276
