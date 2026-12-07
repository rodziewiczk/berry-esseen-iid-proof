module

public import Step15.CountPlacement.Strip231

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip231

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input17 : CountLeafInput :=
  ⟨(41/64),
   [(5/4)],
   [⟨5, (11/40), (29/105), (-3/4), (-1644222801/2500000000), (8658290039/5000000000), (78125000000000000000/1262667297535827762411), 2⟩],
   [⟨5, (11/40), (29/105), (-1/2), (-445904847/1250000000), (8658290039/5000000000), (781250000000000000000/3788001892607483287233), 3⟩],
   (598425000000/712190272453)⟩

theorem checked17 : input17.check 15 strip231Cell17 strip231Box4.domain := by decide +kernel

def input18 : CountLeafInput :=
  ⟨(41/64),
   [(3/2)],
   [⟨5, (11/40), (29/105), (-1/2), (-445904847/1250000000), (8658290039/5000000000), (781250000000000000000/3788001892607483287233), 3⟩],
   [⟨5, (11/40), (29/105), 0, (2120844247/10000000000), (8658290039/5000000000), (625000000000000000000/1262667297535827762411), 4⟩],
   (144694742809657503/89023784056625000)⟩

theorem checked18 : input18.check 15 strip231Cell18 strip231Box4.domain := by decide +kernel

def lookup4 : ℕ → Option (CertifiedRectangle strip231Box4.domain 15)
  | 17 => some ⟨strip231Cell17, input17.certify checked17⟩
  | 18 => some ⟨strip231Cell18, input18.certify checked18⟩
  | _ => none

theorem covers4 : strip231Box4.checkLeaves lookup4 := by decide +kernel

end Sharp.Step15.Leaves.Strip231
