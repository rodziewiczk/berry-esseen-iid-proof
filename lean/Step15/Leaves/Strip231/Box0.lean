module

public import Step15.CountPlacement.Strip231

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip231

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(27/32),
   [(5/4)],
   [⟨4, (11/40), (29/105), (-3/4), (-1726945299/2500000000), (8658290039/5000000000), (-250000000000000000000/484864242145189135663), 3⟩],
   [⟨4, (11/40), (29/105), (-1/2), (-4608701723/10000000000), (8658290039/5000000000), (-180000000000000000000/484864242145189135663), 3⟩],
   (-190268539593936655246789720702887/170050661569767752000000000000000)⟩

theorem checked0 : input0.check 15 strip231Cell0 strip231Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(27/32),
   [1],
   [⟨4, (11/40), (29/105), (-1/2), (-4608701723/10000000000), (8658290039/5000000000), (-180000000000000000000/484864242145189135663), 3⟩],
   [⟨4, (11/40), (29/105), (-3/8), (-1704533421/5000000000), (8658290039/5000000000), (-145000000000000000000/484864242145189135663), 2⟩],
   (-217686597750000000/233819659658430659)⟩

theorem checked1 : input1.check 15 strip231Cell1 strip231Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(27/32),
   [1],
   [⟨4, (11/40), (29/105), (-3/8), (-1704533421/5000000000), (8658290039/5000000000), (-145000000000000000000/484864242145189135663), 2⟩],
   [⟨4, (11/40), (29/105), (-5/16), (-2799074167/10000000000), (8658290039/5000000000), (-127500000000000000000/484864242145189135663), 2⟩],
   (-6739280953125000/8062746884773471)⟩

theorem checked2 : input2.check 15 strip231Cell2 strip231Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨4, (11/40), (29/105), (-5/16), (-2799074167/10000000000), (8658290039/5000000000), (-127500000000000000000/484864242145189135663), 2⟩],
   [⟨4, (11/40), (29/105), (-1/4), (-2183265179/10000000000), (8658290039/5000000000), (-110000000000000000000/484864242145189135663), 2⟩],
   (-169302811710937500/233819659658430659)⟩

theorem checked3 : input3.check 15 strip231Cell3 strip231Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨4, (11/40), (29/105), (-1/4), (-2183265179/10000000000), (8658290039/5000000000), (-110000000000000000000/484864242145189135663), 2⟩],
   [⟨4, (11/40), (29/105), 0, (40315837/1250000000), (8658290039/5000000000), (-40000000000000000000/484864242145189135663), 2⟩],
   (-14936421511339341259737/21256332696220969000000)⟩

theorem checked4 : input4.check 15 strip231Cell4 strip231Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip231Box0.domain 15)
  | 0 => some ⟨strip231Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip231Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip231Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip231Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip231Cell4, input4.certify checked4⟩
  | _ => none

theorem covers0 : strip231Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip231
