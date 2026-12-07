module

public import Step15.CountPlacement.Strip231

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip231

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input12 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨4, (11/40), (29/105), (-1/4), (-2183265179/10000000000), (8658290039/5000000000), (-110000000000000000000/484864242145189135663), 2⟩],
   [⟨4, (11/40), (29/105), 0, (40315837/1250000000), (8658290039/5000000000), (-40000000000000000000/484864242145189135663), 2⟩],
   (-1520770773837894327865449399026709/6160032471922415375000000000000000)⟩

theorem checked12 : input12.check 15 strip231Cell12 strip231Box3.domain := by decide +kernel

def input13 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨4, (11/40), (29/105), 0, (40315837/1250000000), (8658290039/5000000000), (-40000000000000000000/484864242145189135663), 2⟩],
   [⟨4, (11/40), (29/105), (1/8), (794527311/5000000000), (8658290039/5000000000), (-5000000000000000000/484864242145189135663), 2⟩],
   0⟩

theorem checked13 : input13.check 15 strip231Cell13 strip231Box3.domain := by decide +kernel

def input14 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨4, (11/40), (29/105), (1/8), (794527311/5000000000), (8658290039/5000000000), (-5000000000000000000/484864242145189135663), 2⟩],
   [⟨4, (11/40), (29/105), (3/16), (444616951/2000000000), (8658290039/5000000000), (97656250000000000000/3788001892607483287233), 2⟩],
   (99737500000/712190272453)⟩

theorem checked14 : input14.check 15 strip231Cell14 strip231Box3.domain := by decide +kernel

def input15 : CountLeafInput :=
  ⟨(41/64),
   [(5/4)],
   [⟨5, (11/40), (29/105), (-13/16), (-1467194563/2000000000), (8658290039/5000000000), (97656250000000000000/3788001892607483287233), 2⟩],
   [⟨5, (11/40), (29/105), (-3/4), (-1644222801/2500000000), (8658290039/5000000000), (78125000000000000000/1262667297535827762411), 2⟩],
   (199475000000/712190272453)⟩

theorem checked15 : input15.check 15 strip231Cell15 strip231Box3.domain := by decide +kernel

def input16 : CountLeafInput :=
  ⟨(41/64),
   [1],
   [⟨5, (11/40), (29/105), (-3/4), (-1644222801/2500000000), (8658290039/5000000000), (78125000000000000000/1262667297535827762411), 2⟩],
   [⟨5, (11/40), (29/105), (-1/2), (-445904847/1250000000), (8658290039/5000000000), (781250000000000000000/3788001892607483287233), 3⟩],
   (17399031520461147/44511892028312500)⟩

theorem checked16 : input16.check 15 strip231Cell16 strip231Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip231Box3.domain 15)
  | 12 => some ⟨strip231Cell12, input12.certify checked12⟩
  | 13 => some ⟨strip231Cell13, input13.certify checked13⟩
  | 14 => some ⟨strip231Cell14, input14.certify checked14⟩
  | 15 => some ⟨strip231Cell15, input15.certify checked15⟩
  | 16 => some ⟨strip231Cell16, input16.certify checked16⟩
  | _ => none

theorem covers3 : strip231Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step15.Leaves.Strip231
