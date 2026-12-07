module

public import Step15.CountPlacement.Strip305

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip305

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨5, (61/168), (51/140), (-1/2), (-1215787023/2500000000), (1164870649/625000000), (-5625000000000000000000/10872126056578298813539), 3⟩],
   [⟨5, (61/168), (611/1680), 0, 0, (18631413543/10000000000), (-31875000000000000000000/130419894794945070113659), 2⟩, ⟨5, (611/1680), (51/140), 0, 0, (1164870649/625000000), (-8125000000000000000000/32616378169734896440617), 2⟩],
   (-1620008705752773772870514204952606639/2294686911173783782750000000000000000)⟩

theorem checked0 : input0.check 15 strip305Cell0 strip305Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(31/32),
   [(-1/4), (2717/2048)],
   [⟨5, (61/168), (611/1680), 0, 0, (18631413543/10000000000), (-31875000000000000000000/130419894794945070113659), 2⟩, ⟨5, (611/1680), (51/140), 0, 0, (1164870649/625000000), (-8125000000000000000000/32616378169734896440617), 2⟩],
   [⟨5, (61/168), (51/140), (1/2), (5005804959/10000000000), (1164870649/625000000), (78125000000000000000/4077047272065129851139), 2⟩],
   (-19345750115003348930649/31650853947224603900000)⟩

theorem checked1 : input1.check 15 strip305Cell1 strip305Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip305Box0.domain 15)
  | 0 => some ⟨strip305Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip305Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip305Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip305
