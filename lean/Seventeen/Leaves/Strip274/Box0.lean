module

public import Seventeen.CountPlacement.Strip274

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip274

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨5, (137/420), (55/168), (-1/2), (-4690379461/10000000000), (19347985153/10000000000), (-27968750000000000000000/50788461023623769747763), 3⟩],
   [⟨5, (137/420), (55/168), 0, (26142743/10000000000), (19347985153/10000000000), (-781250000000000000000/2673076895980198407777), 2⟩],
   (-11464435514108049012073221790968296613/12315842731250613156954687500000000000)⟩

theorem checked0 : input0.check 17 strip274Cell0 strip274Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨5, (137/420), (55/168), 0, (26142743/10000000000), (19347985153/10000000000), (-781250000000000000000/2673076895980198407777), 2⟩],
   [⟨5, (137/420), (55/168), (1/4), (1267052431/5000000000), (19347985153/10000000000), (-8281250000000000000000/50788461023623769747763), 2⟩],
   (-177030415168122436796531943/286623249018196088016400000)⟩

theorem checked1 : input1.check 17 strip274Cell1 strip274Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip274Box0.domain 17)
  | 0 => some ⟨strip274Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip274Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip274Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip274
