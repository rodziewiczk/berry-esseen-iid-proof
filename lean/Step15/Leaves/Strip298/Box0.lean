module

public import Step15.CountPlacement.Strip298

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip298

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨5, (149/420), (299/840), (-1/2), (-4919017191/10000000000), (148351027/80000000), (-58750000000000000000000/129807148597024122315343), 3⟩],
   [⟨5, (149/420), (199/560), 0, 0, (18536927087/10000000000), (-23125000000000000000000/129758489603903348121857), 2⟩, ⟨5, (199/560), (299/840), 0, 0, (148351027/80000000), (-23750000000000000000000/129807148597024122315343), 2⟩],
   (-750579389171543953929694094757032548665792285249878277/1289995337005151852736812500000000000000000000000000000)⟩

theorem checked0 : input0.check 15 strip298Cell0 strip298Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip298Box0.domain 15)
  | 0 => some ⟨strip298Cell0, input0.certify checked0⟩
  | _ => none

theorem covers0 : strip298Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip298
