module

public import Step16.CountPlacement.Strip353

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip353

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨6, (353/840), (101/240), 0, 0, (3949542871/2000000000), (-1375000000/3702696441), 2⟩, ⟨6, (101/240), (59/140), 0, 0, (9875758819/5000000000), (-13000000000/34565155863), 2⟩],
   [⟨6, (353/840), (59/140), (1/2), (5115046693/10000000000), (9875758819/5000000000), (-4250000000/34565155863), 2⟩],
   (-2898542573266352940721196498030669111/8297583512349677870587500000000000000)⟩

theorem checked0 : input0.check 16 strip353Cell0 strip353Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨7, (353/840), (59/140), (-1/2), (-632535617/1250000000), (9875758819/5000000000), (-4250000000/34565155863), 2⟩],
   [⟨7, (353/840), (59/140), 0, (79779699/10000000000), (9875758819/5000000000), (1800000000000000000000/13826062348003456515587), 2⟩],
   (194368440000000/424273804232933)⟩

theorem checked1 : input1.check 16 strip353Cell1 strip353Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨7, (353/840), (59/140), 0, (79779699/10000000000), (9875758819/5000000000), (1800000000000000000000/13826062348003456515587), 2⟩],
   [⟨7, (353/840), (59/140), (1/2), (1009541003/2000000000), (9875758819/5000000000), (5300000000000000000000/13826062348003456515587), 3⟩],
   (11755989094363852779/16970952169317320000)⟩

theorem checked2 : input2.check 16 strip353Cell2 strip353Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip353Box0.domain 16)
  | 0 => some ⟨strip353Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip353Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip353Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip353Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip353
