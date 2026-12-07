module

public import Seventeen.CountPlacement.Strip260

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip260

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨5, (13/42), (87/280), (-1/2), (-1201119941/2500000000), (1908115723/1000000000), (-10950000000000000000000/26713620120872456434201), 3⟩],
   [⟨5, (13/42), (87/280), 0, (30276907/5000000000), (1908115723/1000000000), (-3950000000000000000000/26713620120872456434201), 2⟩],
   (-183428571515061765897869340432706753488420446469/299556646087263584899902343750000000000000000000)⟩

theorem checked0 : input0.check 17 strip260Cell0 strip260Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip260Box0.domain 17)
  | 0 => some ⟨strip260Cell0, input0.certify checked0⟩
  | _ => none

theorem covers0 : strip260Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip260
