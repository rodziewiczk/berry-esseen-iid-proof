module

public import Step15.CountPlacement.Strip296

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip296

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨5, (37/105), (99/280), (-1/2), (-985937303/2000000000), (4628971337/2500000000), (-56250000000000000000000/129611197421364387183511), 3⟩],
   [⟨5, (37/105), (593/1680), 0, 0, (18508808691/10000000000), (-3437500000000000000000/21593610136972718753741), 2⟩, ⟨5, (593/1680), (99/280), 0, 0, (4628971337/2500000000), (-21250000000000000000000/129611197421364387183511), 2⟩],
   (-249031400847764288110935986683468230640284845572184853/427310887056117162964000000000000000000000000000000000)⟩

theorem checked0 : input0.check 15 strip296Cell0 strip296Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip296Box0.domain 15)
  | 0 => some ⟨strip296Cell0, input0.certify checked0⟩
  | _ => none

theorem covers0 : strip296Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip296
