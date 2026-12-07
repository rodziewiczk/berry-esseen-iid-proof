module

public import Seventeen.CountPlacement.Strip251

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip251

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(9/8),
   [0],
   [⟨4, (251/840), (3/10), (1/4), (1578830483/5000000000), (4723610907/2500000000), (-4250000000000000000000/9447221811873563976599), 3⟩],
   [⟨4, (251/840), (3/10), (1/2), (115306499/200000000), (4723610907/2500000000), (-3000000000000000000000/9447221811873563976599), 2⟩],
   (-6123546470781085749686875597568081933/5918900222078003328000000000000000000)⟩

theorem checked0 : input0.check 17 strip251Cell0 strip251Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨5, (251/840), (3/10), (-1/2), (-4798989731/10000000000), (4723610907/2500000000), (-3000000000000000000000/9447221811873563976599), 2⟩],
   [⟨5, (251/840), (3/10), 0, (3460343/200000000), (4723610907/2500000000), (-500000000000000000000/9447221811873563976599), 2⟩],
   (-18032762323198853133829/28185239152752396800000)⟩

theorem checked1 : input1.check 17 strip251Cell1 strip251Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip251Box0.domain 17)
  | 0 => some ⟨strip251Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip251Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip251Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip251
