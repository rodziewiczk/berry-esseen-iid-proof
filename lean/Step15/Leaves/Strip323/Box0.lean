module

public import Step15.CountPlacement.Strip323

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip323

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨5, (323/840), (27/70), 0, (19312003/5000000000), (18852272099/10000000000), (-13750000000000000000000/32991476165294942923019), 3⟩],
   [⟨5, (323/840), (27/70), (1/2), (1037065011/2000000000), (18852272099/10000000000), (-5000000000000000000000/32991476165294942923019), 2⟩],
   (-7544512127567747987780521795783080837267809217123/13016962962350051259062500000000000000000000000000)⟩

theorem checked0 : input0.check 15 strip323Cell0 strip323Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip323Box0.domain 15)
  | 0 => some ⟨strip323Cell0, input0.certify checked0⟩
  | _ => none

theorem covers0 : strip323Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip323
