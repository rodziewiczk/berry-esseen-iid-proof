module

public import Step15.CountPlacement.Strip231

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip231

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input9 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨4, (11/40), (29/105), (-1/2), (-4608701723/10000000000), (8658290039/5000000000), (-180000000000000000000/484864242145189135663), 3⟩],
   [⟨4, (11/40), (29/105), 0, (40315837/1250000000), (8658290039/5000000000), (-40000000000000000000/484864242145189135663), 2⟩],
   (-15022231064234183591519456722977/59515116429011650000000000000000)⟩

theorem checked9 : input9.check 15 strip231Cell9 strip231Box2.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨4, (11/40), (29/105), 0, (40315837/1250000000), (8658290039/5000000000), (-40000000000000000000/484864242145189135663), 2⟩],
   [⟨4, (11/40), (29/105), (1/4), (2856525271/10000000000), (8658290039/5000000000), (78125000000000000000/1262667297535827762411), 2⟩],
   (199475000000/712190272453)⟩

theorem checked10 : input10.check 15 strip231Cell10 strip231Box2.domain := by decide +kernel

def input11 : CountLeafInput :=
  ⟨(27/32),
   [0],
   [⟨4, (11/40), (29/105), (1/4), (2856525271/10000000000), (8658290039/5000000000), (78125000000000000000/1262667297535827762411), 2⟩],
   [⟨4, (11/40), (29/105), (1/2), (1342007083/2500000000), (8658290039/5000000000), (781250000000000000000/3788001892607483287233), 3⟩],
   (5024853409866363/12948914044600000)⟩

theorem checked11 : input11.check 15 strip231Cell11 strip231Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip231Box2.domain 15)
  | 9 => some ⟨strip231Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip231Cell10, input10.certify checked10⟩
  | 11 => some ⟨strip231Cell11, input11.certify checked11⟩
  | _ => none

theorem covers2 : strip231Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip231
