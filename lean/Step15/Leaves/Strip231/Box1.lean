module

public import Step15.CountPlacement.Strip231

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip231

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input5 : CountLeafInput :=
  ⟨(27/32),
   [(5/4)],
   [⟨4, (11/40), (29/105), (-3/4), (-1726945299/2500000000), (8658290039/5000000000), (-250000000000000000000/484864242145189135663), 3⟩],
   [⟨4, (11/40), (29/105), (-1/2), (-4608701723/10000000000), (8658290039/5000000000), (-180000000000000000000/484864242145189135663), 3⟩],
   (-9816487876504509485948547189512319/8745332568600185305000000000000000)⟩

theorem checked5 : input5.check 15 strip231Cell5 strip231Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(27/32),
   [1],
   [⟨4, (11/40), (29/105), (-1/2), (-4608701723/10000000000), (8658290039/5000000000), (-180000000000000000000/484864242145189135663), 3⟩],
   [⟨4, (11/40), (29/105), (-3/8), (-1704533421/5000000000), (8658290039/5000000000), (-145000000000000000000/484864242145189135663), 2⟩],
   (-1632649483125000000/1749066513720037061)⟩

theorem checked6 : input6.check 15 strip231Cell6 strip231Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨4, (11/40), (29/105), (-3/8), (-1704533421/5000000000), (8658290039/5000000000), (-145000000000000000000/484864242145189135663), 2⟩],
   [⟨4, (11/40), (29/105), (-1/4), (-2183265179/10000000000), (8658290039/5000000000), (-110000000000000000000/484864242145189135663), 2⟩],
   (-43323948984375000/60312638404139209)⟩

theorem checked7 : input7.check 15 strip231Cell7 strip231Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨4, (11/40), (29/105), (-1/4), (-2183265179/10000000000), (8658290039/5000000000), (-110000000000000000000/484864242145189135663), 2⟩],
   [⟨4, (11/40), (29/105), 0, (40315837/1250000000), (8658290039/5000000000), (-40000000000000000000/484864242145189135663), 2⟩],
   (-44809264534018023779211/63602418680728620400000)⟩

theorem checked8 : input8.check 15 strip231Cell8 strip231Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip231Box1.domain 15)
  | 5 => some ⟨strip231Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip231Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip231Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip231Cell8, input8.certify checked8⟩
  | _ => none

theorem covers1 : strip231Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip231
