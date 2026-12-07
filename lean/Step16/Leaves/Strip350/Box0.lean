module

public import Step16.CountPlacement.Strip350

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip350

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(33/32),
   [],
   [⟨6, (5/12), (701/1680), 0, 0, (19724275707/10000000000), (-17750000000/51776223723), 2⟩, ⟨6, (701/1680), (117/280), 0, 0, (246603199/125000000), (-12000000000/34524447853), 2⟩],
   [⟨6, (5/12), (117/280), (1/2), (5068974507/10000000000), (246603199/125000000), (-3250000000/34524447853), 2⟩],
   (-3132764809773077199004262367889918033/12038706184111414875000000000000000000)⟩

theorem checked0 : input0.check 16 strip350Cell0 strip350Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨7, (5/12), (117/280), (-1/2), (-5032404983/10000000000), (246603199/125000000), (-3250000000/34524447853), 2⟩],
   [⟨7, (5/12), (117/280), 0, (133954123/10000000000), (246603199/125000000), (1100000000000000000000/6904889572001726222393), 2⟩],
   (1276640000/2300697693)⟩

theorem checked1 : input1.check 16 strip350Cell1 strip350Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨7, (5/12), (117/280), 0, (133954123/10000000000), (246603199/125000000), (1100000000000000000000/6904889572001726222393), 2⟩],
   [⟨7, (5/12), (117/280), (1/2), (5089286209/10000000000), (246603199/125000000), (2850000000000000000000/6904889572001726222393), 3⟩],
   (3398396913440695837/4793120193750000000)⟩

theorem checked2 : input2.check 16 strip350Cell2 strip350Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip350Box0.domain 16)
  | 0 => some ⟨strip350Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip350Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip350Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip350Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip350
