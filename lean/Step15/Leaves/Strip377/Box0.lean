module

public import Step15.CountPlacement.Strip377

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip377

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(17/16),
   [],
   [⟨6, (377/840), (9/20), 0, (1030663/5000000000), (4816962217/2500000000), (-500000000000000000000/1284523257728728867153), 3⟩],
   [⟨6, (377/840), (9/20), (1/2), (519959123/1000000000), (4816962217/2500000000), (-500000000000000000000/3853569773186186601459), 2⟩],
   (-39743769287103309702903055857011613/110079482405176136125000000000000000)⟩

theorem checked0 : input0.check 15 strip377Cell0 strip377Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨7, (377/840), (9/20), (-1/2), (-100666813/200000000), (4816962217/2500000000), (-500000000000000000000/3853569773186186601459), 2⟩],
   [⟨7, (377/840), (9/20), 0, (100264163/10000000000), (4816962217/2500000000), (39062500000000000000/301060138590763926417), 2⟩],
   (9387499736256485823/27130278215072500000)⟩

theorem checked1 : input1.check 15 strip377Cell1 strip377Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip377Box0.domain 15)
  | 0 => some ⟨strip377Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip377Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip377Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip377
