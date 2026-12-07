module

public import Step16.CountPlacement.Strip310

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip310

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input4 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨6, (31/84), (311/840), 0, (23614607/10000000000), (19314734193/10000000000), (16000000000000000000000/405609418116101402354529), 2⟩],
   [⟨6, (31/84), (311/840), (1/2), (5040645121/10000000000), (19314734193/10000000000), (121000000000000000000000/405609418116101402354529), 3⟩],
   (979487445720051098649/991030617421750000000)⟩

theorem checked4 : input4.check 16 strip310Cell4 strip310Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip310Box1.domain 16)
  | 4 => some ⟨strip310Cell4, input4.certify checked4⟩
  | _ => none

theorem covers1 : strip310Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip310
