module

public import Seventeen.CountPlacement.Strip397

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip397

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨8, (397/840), (199/420), (-1/2), (-1017253427/2000000000), (5146806657/2500000000), (-116500000000000000000000/432331759102504232183289), 2⟩],
   [⟨8, (397/840), (53/112), 0, 0, (20585924643/10000000000), (-31250000000000000000/1441014724940254275119), 2⟩, ⟨8, (53/112), (199/420), 0, 0, (5146806657/2500000000), (-11500000000000000000000/432331759102504232183289), 2⟩],
   (-700092754146281636866530027421747096653/12879564609846493218448750000000000000000)⟩

theorem checked0 : input0.check 17 strip397Cell0 strip397Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨8, (397/840), (53/112), 0, 0, (20585924643/10000000000), (-31250000000000000000/1441014724940254275119), 2⟩, ⟨8, (53/112), (199/420), 0, 0, (5146806657/2500000000), (-11500000000000000000000/432331759102504232183289), 2⟩],
   [⟨8, (397/840), (199/420), (1/2), (4958989137/10000000000), (5146806657/2500000000), (23375000000000000000000/108082939797298576543671), 3⟩],
   (42673752270227403507/91462028743807812500)⟩

theorem checked1 : input1.check 17 strip397Cell1 strip397Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip397Box0.domain 17)
  | 0 => some ⟨strip397Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip397Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip397Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip397
