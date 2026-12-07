module

public import Step16.CountPlacement.Strip290

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip290

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨5, (29/84), (97/280), (-1/2), (-2382338939/5000000000), (4758317101/2500000000), (-182500000/333082197), 3⟩],
   [⟨5, (29/84), (83/240), 0, 0, (19025567593/10000000000), (-2000000000/7134587847), 2⟩, ⟨5, (83/240), (97/280), 0, 0, (4758317101/2500000000), (-95000000/333082197), 2⟩],
   (-8607434483762655365678403787787962153/10038285315786371375000000000000000000)⟩

theorem checked0 : input0.check 16 strip290Cell0 strip290Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨5, (29/84), (83/240), 0, 0, (19025567593/10000000000), (-2000000000/7134587847), 2⟩, ⟨5, (83/240), (97/280), 0, 0, (4758317101/2500000000), (-95000000/333082197), 2⟩],
   [⟨5, (29/84), (97/280), (1/4), (2484200323/10000000000), (4758317101/2500000000), (-51250000/333082197), 2⟩],
   (-4621523755589021711157/7552745449634068750000)⟩

theorem checked1 : input1.check 16 strip290Cell1 strip290Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip290Box0.domain 16)
  | 0 => some ⟨strip290Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip290Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip290Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip290
