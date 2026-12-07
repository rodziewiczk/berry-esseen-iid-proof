module

public import Step16.CountPlacement.Strip225

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip225

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(57/64),
   [1],
   [⟨4, (15/56), (268298610257777/1000000000000000), (-3/4), (-6609700321/10000000000), (17722955329/10000000000), (-65173610257777/110768470800000), 3⟩],
   [⟨4, (15/56), (268298610257777/1000000000000000), (-1/2), (-274702643/625000000), (17722955329/10000000000), (-16516203419259/36922823600000), 3⟩],
   (-202378295313424032225908625922075599360000/136343328997410757307878044516225364439897)⟩

theorem checked0 : input0.check 16 strip225Cell0 strip225Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨4, (15/56), (113/420), (-1/2), (-4516406127/10000000000), (8869295299/5000000000), (-42250000000/93127600629), 3⟩],
   [⟨4, (15/56), (113/420), 0, (11822067/400000000), (8869295299/5000000000), (-16000000000/93127600629), 2⟩],
   (-189059169626119374067760354237331146580478154305119/280308650285432227050781250000000000000000000000000)⟩

theorem checked1 : input1.check 16 strip225Cell1 strip225Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip225Box0.domain 16)
  | 0 => some ⟨strip225Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip225Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip225Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip225
