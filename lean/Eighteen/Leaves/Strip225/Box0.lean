module

public import Eighteen.CountPlacement.Strip225

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip225

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(33/32),
   [],
   [⟨4, (15/56), (113/420), 0, (258845987/5000000000), (376292331/200000000), (-59000000000000000000000/131702315840788125532617), 3⟩],
   [⟨4, (15/56), (113/420), (1/4), (148844843/500000000), (376292331/200000000), (-41500000000000000000000/131702315840788125532617), 3⟩],
   (-18025994686303651280734545762816/15994296265853405590057373046875)⟩

theorem checked0 : input0.check 18 strip225Cell0 strip225Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(33/32),
   [0],
   [⟨4, (15/56), (113/420), (1/4), (148844843/500000000), (376292331/200000000), (-41500000000000000000000/131702315840788125532617), 3⟩],
   [⟨4, (15/56), (113/420), (1/2), (692636987/1250000000), (376292331/200000000), (-8000000000000000000000/43900771946929375177539), 2⟩],
   (-252973178536943671487877/361449034509989237500000)⟩

theorem checked1 : input1.check 18 strip225Cell1 strip225Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(13/16),
   [(7/4)],
   [⟨5, (1614169287237677/6000000000000000), (113/420), (-1/2), (-4378235899/10000000000), (376292331/200000000), (-8000000000000000000000/43900771946929375177539), 2⟩],
   [⟨5, (1614169287237677/6000000000000000), (113/420), 0, (762257669/10000000000), (376292331/200000000), (250000000000000000/2993234451602673929), 2⟩],
   (-723299042793419052876794152077061357270125519339663/998582933008452770840352196404414781912056581800000)⟩

theorem checked2 : input2.check 18 strip225Cell2 strip225Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip225Box0.domain 18)
  | 0 => some ⟨strip225Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip225Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip225Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip225Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip225
