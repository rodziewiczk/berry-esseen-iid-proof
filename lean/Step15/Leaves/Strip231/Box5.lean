module

public import Step15.CountPlacement.Strip231

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip231

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input19 : CountLeafInput :=
  ⟨(41/64),
   [(5/4)],
   [⟨5, (11/40), (463/1680), (-3/4), (-806994159/1250000000), (17305021071/10000000000), (63476562500000000000/946368339908686265781), 2⟩],
   [⟨5, (11/40), (463/1680), (-11/16), (-5698384827/10000000000), (17305021071/10000000000), (97656250000000000000/946368339908686265781), 2⟩],
   (299212500000/712190272453)⟩

theorem checked19 : input19.check 15 strip231Cell19 strip231Box5.domain := by decide +kernel

def input20 : CountLeafInput :=
  ⟨(41/64),
   [(5/4)],
   [⟨5, (463/1680), (29/105), (-3/4), (-161945057/250000000), (8658290039/5000000000), (78125000000000000000/1262667297535827762411), 2⟩],
   [⟨5, (463/1680), (29/105), (-11/16), (-1430594581/2500000000), (8658290039/5000000000), (371093750000000000000/3788001892607483287233), 2⟩],
   (1005354000000000/2517665751434917)⟩

theorem checked20 : input20.check 15 strip231Cell20 strip231Box5.domain := by decide +kernel

def input21 : CountLeafInput :=
  ⟨(41/64),
   [(3/2)],
   [⟨5, (11/40), (29/105), (-11/16), (-727437833/1250000000), (8658290039/5000000000), (371093750000000000000/3788001892607483287233), 2⟩],
   [⟨5, (11/40), (29/105), (-5/8), (-5064787099/10000000000), (8658290039/5000000000), (507812500000000000000/3788001892607483287233), 2⟩],
   (398950000000/712190272453)⟩

theorem checked21 : input21.check 15 strip231Cell21 strip231Box5.domain := by decide +kernel

def input22 : CountLeafInput :=
  ⟨(41/64),
   [1],
   [⟨5, (11/40), (29/105), (-5/8), (-5064787099/10000000000), (8658290039/5000000000), (507812500000000000000/3788001892607483287233), 2⟩],
   [⟨5, (11/40), (29/105), (-1/2), (-445904847/1250000000), (8658290039/5000000000), (781250000000000000000/3788001892607483287233), 3⟩],
   (598425000000/712190272453)⟩

theorem checked22 : input22.check 15 strip231Cell22 strip231Box5.domain := by decide +kernel

def input23 : CountLeafInput :=
  ⟨(41/64),
   [(7/4)],
   [⟨5, (11/40), (29/105), (-1/2), (-445904847/1250000000), (8658290039/5000000000), (781250000000000000000/3788001892607483287233), 3⟩],
   [⟨5, (11/40), (29/105), 0, (2120844247/10000000000), (8658290039/5000000000), (625000000000000000000/1262667297535827762411), 4⟩],
   (18141965487444972/11127973007078125)⟩

theorem checked23 : input23.check 15 strip231Cell23 strip231Box5.domain := by decide +kernel

def lookup5 : ℕ → Option (CertifiedRectangle strip231Box5.domain 15)
  | 19 => some ⟨strip231Cell19, input19.certify checked19⟩
  | 20 => some ⟨strip231Cell20, input20.certify checked20⟩
  | 21 => some ⟨strip231Cell21, input21.certify checked21⟩
  | 22 => some ⟨strip231Cell22, input22.certify checked22⟩
  | 23 => some ⟨strip231Cell23, input23.certify checked23⟩
  | _ => none

theorem covers5 : strip231Box5.checkLeaves lookup5 := by decide +kernel

end Sharp.Step15.Leaves.Strip231
