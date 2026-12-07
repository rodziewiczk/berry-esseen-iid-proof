module

public import Step16.CountPlacement.Strip222

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip222

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(7/8),
   [(3/2)],
   [⟨4, (37/140), (223/840), (-3/4), (-6761519657/10000000000), (3532691509/2000000000), (-26187500000/46366576053), 3⟩],
   [⟨4, (37/140), (223/840), (-1/2), (-4521462807/10000000000), (3532691509/2000000000), (-19625000000/46366576053), 3⟩],
   (-4381428306450071110131667660435011374481/3218914836908127439208750000000000000000)⟩

theorem checked0 : input0.check 16 strip222Cell0 strip222Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(7/8),
   [1],
   [⟨4, (37/140), (223/840), (-1/2), (-4521462807/10000000000), (3532691509/2000000000), (-19625000000/46366576053), 3⟩],
   [⟨4, (37/140), (223/840), (-3/8), (-1673615001/5000000000), (3532691509/2000000000), (-16343750000/46366576053), 3⟩],
   (-17435682673500000000/15237466683588768943)⟩

theorem checked1 : input1.check 16 strip222Cell1 strip222Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨4, (37/140), (223/840), (-3/8), (-1673615001/5000000000), (3532691509/2000000000), (-16343750000/46366576053), 3⟩],
   [⟨4, (37/140), (223/840), (-1/4), (-535837567/2500000000), (3532691509/2000000000), (-13062500000/46366576053), 2⟩],
   (-2407044966203062500000/2575131869526501951367)⟩

theorem checked2 : input2.check 16 strip222Cell2 strip222Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨4, (37/140), (223/840), (-1/4), (-535837567/2500000000), (3532691509/2000000000), (-13062500000/46366576053), 2⟩],
   [⟨4, (37/140), (223/840), 0, (165427747/5000000000), (3532691509/2000000000), (-6500000000/46366576053), 2⟩],
   (-91775921875996884400437549/128756593476325097568350000)⟩

theorem checked3 : input3.check 16 strip222Cell3 strip222Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip222Box0.domain 16)
  | 0 => some ⟨strip222Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip222Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip222Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip222Cell3, input3.certify checked3⟩
  | _ => none

theorem covers0 : strip222Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip222
