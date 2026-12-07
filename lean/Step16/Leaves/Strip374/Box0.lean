module

public import Step16.CountPlacement.Strip374

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip374

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨7, (187/420), (25/56), (-1/2), (-5105249133/10000000000), (795394909/400000000), (-3750000000/11599509089), 2⟩],
   [⟨7, (187/420), (499/1120), 0, 0, (19880991589/10000000000), (-750000000/11597245093), 2⟩, ⟨7, (499/1120), (107/240), 0, 0, (19882292513/10000000000), (-125000000/1863964923), 2⟩, ⟨7, (107/240), (1499/3360), 0, 0, (795343449/400000000), (-1812500000/26097206919), 2⟩, ⟨7, (1499/3360), (25/56), 0, 0, (795394909/400000000), (-2500000000/34798527267), 2⟩],
   (-7384317161282787965787405208666133/38200732664468177944335937500000000)⟩

theorem checked0 : input0.check 16 strip374Cell0 strip374Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨7, (187/420), (499/1120), 0, 0, (19880991589/10000000000), (-750000000/11597245093), 2⟩, ⟨7, (499/1120), (107/240), 0, 0, (19882292513/10000000000), (-125000000/1863964923), 2⟩, ⟨7, (107/240), (1499/3360), 0, 0, (795343449/400000000), (-1812500000/26097206919), 2⟩, ⟨7, (1499/3360), (25/56), 0, 0, (795394909/400000000), (-2500000000/34798527267), 2⟩],
   [⟨7, (187/420), (25/56), (1/2), (492571773/1000000000), (795394909/400000000), (12500000000000000000000/69597054548017399263637), 3⟩],
   (23292659121786117/39805959904081250)⟩

theorem checked1 : input1.check 16 strip374Cell1 strip374Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(23/32),
   [1],
   [⟨8, (2231216730249/5000000000000), (25/56), (-1/2), (-4383676213/10000000000), (795394909/400000000), (12500000000000000000000/69597054548017399263637), 3⟩],
   [⟨8, (2231216730249/5000000000000), (25/56), 0, (953639169/10000000000), (795394909/400000000), (30000000000000000000000/69597054548017399263637), 3⟩],
   (50302686797940000000000000000000/86021667956294481622276384928089)⟩

theorem checked2 : input2.check 16 strip374Cell2 strip374Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip374Box0.domain 16)
  | 0 => some ⟨strip374Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip374Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip374Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip374Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip374
