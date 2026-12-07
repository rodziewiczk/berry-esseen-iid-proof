module

public import Step16.CountPlacement.Strip265

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip265

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(55/64),
   [1],
   [⟨5, (53/168), (19/60), (-3/4), (-3618212647/5000000000), (372140953/200000000), (-109375000/249201531), 3⟩],
   [⟨5, (53/168), (19/60), (-1/2), (-4867053919/10000000000), (372140953/200000000), (-531250000/1744410717), 2⟩],
   (-13576919275087099286405444151251133/14671760345012981353759765625000000)⟩

theorem checked0 : input0.check 16 strip265Cell0 strip265Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨5, (53/168), (19/60), (-1/2), (-4867053919/10000000000), (372140953/200000000), (-531250000/1744410717), 2⟩],
   [⟨5, (53/168), (19/60), 0, (25253321/2000000000), (372140953/200000000), (-62500000/1744410717), 2⟩],
   (-310222789145177456005029/493641856636779624062500)⟩

theorem checked1 : input1.check 16 strip265Cell1 strip265Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip265Box0.domain 16)
  | 0 => some ⟨strip265Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip265Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip265Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip265
