module

public import Step15.CountPlacement.Strip285

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip285

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(7/8),
   [1],
   [⟨5, (19/56), (143/420), (-3/4), (-728875761/1000000000), (573527523/312500000), (-60000000000000000000000/128470165133082800816621), 3⟩],
   [⟨5, (19/56), (143/420), (-1/2), (-618057601/1250000000), (573527523/312500000), (-42500000000000000000000/128470165133082800816621), 3⟩],
   (-9752212605538420577609516874852147747/10333758719248728275000000000000000000)⟩

theorem checked0 : input0.check 15 strip285Cell0 strip285Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨5, (19/56), (143/420), (-1/2), (-618057601/1250000000), (573527523/312500000), (-42500000000000000000000/128470165133082800816621), 3⟩],
   [⟨5, (19/56), (143/420), 0, (12831/5000000), (573527523/312500000), (-7500000000000000000000/128470165133082800816621), 2⟩],
   (-156499181555833393263/258343967981218206875)⟩

theorem checked1 : input1.check 15 strip285Cell1 strip285Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip285Box0.domain 15)
  | 0 => some ⟨strip285Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip285Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip285Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip285
