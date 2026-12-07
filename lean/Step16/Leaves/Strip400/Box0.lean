module

public import Step16.CountPlacement.Strip400

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip400

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(33/32),
   [],
   [⟨7, (10/21), (267/560), 0, 0, (19978432249/10000000000), (-5500000000/17481128217), 2⟩, ⟨7, (267/560), (401/840), 0, 0, (19979524667/10000000000), (-16750000000/52446252243), 2⟩],
   [⟨7, (10/21), (401/840), (1/2), (1288685061/2500000000), (19979524667/10000000000), (-3625000000/52446252243), 2⟩],
   (-1082679811067625832717128224877325917/5780423701297246100000000000000000000)⟩

theorem checked0 : input0.check 16 strip400Cell0 strip400Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(13/16),
   [1],
   [⟨8, (10/21), (401/840), (-1/2), (-4959809539/10000000000), (19979524667/10000000000), (-3625000000/52446252243), 2⟩],
   [⟨8, (10/21), (401/840), 0, (195379931/10000000000), (19979524667/10000000000), (76000000000000000000000/419570018028104892504507), 2⟩],
   (5739539456988585549/12485819620000000000)⟩

theorem checked1 : input1.check 16 strip400Cell1 strip400Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip400Box0.domain 16)
  | 0 => some ⟨strip400Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip400Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip400Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip400
