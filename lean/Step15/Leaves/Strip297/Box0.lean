module

public import Step15.CountPlacement.Strip297

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip297

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨5, (99/280), (149/420), (-1/2), (-1231162523/2500000000), (1852994451/1000000000), (-57500000000000000000000/129709611554844512460451), 3⟩],
   [⟨5, (99/280), (17/48), 0, 0, (18522930609/10000000000), (-1562500000000000000000/9261465304290816526213), 2⟩, ⟨5, (17/48), (149/420), 0, 0, (1852994451/1000000000), (-22500000000000000000000/129709611554844512460451), 2⟩],
   (-23112824337618427049874773970956685182467769888377/39679285289618725970312500000000000000000000000000)⟩

theorem checked0 : input0.check 15 strip297Cell0 strip297Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip297Box0.domain 15)
  | 0 => some ⟨strip297Cell0, input0.certify checked0⟩
  | _ => none

theorem covers0 : strip297Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip297
