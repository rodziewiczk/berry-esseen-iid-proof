module

public import Seventeen.CountPlacement.Strip231

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip231

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input9 : CountLeafInput :=
  ⟨(49/64),
   [],
   [⟨5, (11/40), (29/105), (-1/2), (-283256599/625000000), (9217453621/5000000000), (-4000000000000000000/37769078248303809099), 2⟩],
   [⟨5, (11/40), (29/105), 0, (720047769/10000000000), (9217453621/5000000000), (32000000000000000000000/193566526065896577479739), 2⟩],
   (518635000000/712190272453)⟩

theorem checked9 : input9.check 17 strip231Cell9 strip231Box2.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(49/64),
   [],
   [⟨5, (11/40), (29/105), 0, (720047769/10000000000), (9217453621/5000000000), (32000000000000000000000/193566526065896577479739), 2⟩],
   [⟨5, (11/40), (29/105), (1/2), (5735151107/10000000000), (9217453621/5000000000), (84500000000000000000000/193566526065896577479739), 3⟩],
   (45876868915429341/30697856571250000)⟩

theorem checked10 : input10.check 17 strip231Cell10 strip231Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip231Box2.domain 17)
  | 9 => some ⟨strip231Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip231Cell10, input10.certify checked10⟩
  | _ => none

theorem covers2 : strip231Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip231
