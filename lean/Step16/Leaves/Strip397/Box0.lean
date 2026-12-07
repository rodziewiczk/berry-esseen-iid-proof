module

public import Step16.CountPlacement.Strip397

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip397

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(65/64),
   [],
   [⟨7, (397/840), (53/112), 0, 0, (19971280401/10000000000), (-100000000/349497407), 2⟩, ⟨7, (53/112), (199/420), 0, 0, (2496567939/1250000000), (-30500000000/104855853417), 2⟩],
   [⟨7, (397/840), (199/420), (1/2), (5106761209/10000000000), (2496567939/1250000000), (-4250000000/104855853417), 2⟩],
   (-251730721350192162545794439853108576663/2587887763596778028424200000000000000000)⟩

theorem checked0 : input0.check 16 strip397Cell0 strip397Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(13/16),
   [1],
   [⟨8, (397/840), (199/420), (-1/2), (-2467343727/5000000000), (2496567939/1250000000), (-4250000000/104855853417), 2⟩],
   [⟨8, (397/840), (199/420), 0, (242105871/10000000000), (2496567939/1250000000), (44000000000000000000000/209711706876052427926719), 3⟩],
   (346893091661751317739/731696229950462500000)⟩

theorem checked1 : input1.check 16 strip397Cell1 strip397Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip397Box0.domain 16)
  | 0 => some ⟨strip397Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip397Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip397Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip397
