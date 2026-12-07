module

public import Step15.CountPlacement.Strip322

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip322

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨5, (23/60), (323/840), 0, (262059/100000000), (4710346817/2500000000), (-53750000000000000000000/131889710851751456026577), 3⟩],
   [⟨5, (23/60), (323/840), (1/2), (5169524547/10000000000), (4710346817/2500000000), (-18750000000000000000000/131889710851751456026577), 2⟩],
   (-1972819051437968742114736975698034668012038041281/3424201274976735338409423828125000000000000000000)⟩

theorem checked0 : input0.check 15 strip322Cell0 strip322Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip322Box0.domain 15)
  | 0 => some ⟨strip322Cell0, input0.certify checked0⟩
  | _ => none

theorem covers0 : strip322Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip322
