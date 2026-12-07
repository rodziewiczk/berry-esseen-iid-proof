module

public import Step15.CountPlacement.Strip278

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip278

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(27/32),
   [1],
   [⟨5, (139/420), (93/280), (-13/16), (-1977634759/2500000000), (18241051763/10000000000), (-3476562500000000000000/7980460144571298365443), 3⟩],
   [⟨5, (139/420), (93/280), (-3/4), (-7326102487/10000000000), (18241051763/10000000000), (-3203125000000000000000/7980460144571298365443), 3⟩],
   (-93248427325202439776080834698936147699/80787083647666252893887500000000000000)⟩

theorem checked0 : input0.check 15 strip278Cell0 strip278Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(27/32),
   [1],
   [⟨5, (139/420), (93/280), (-3/4), (-7326102487/10000000000), (18241051763/10000000000), (-3203125000000000000000/7980460144571298365443), 3⟩],
   [⟨5, (139/420), (93/280), (-1/2), (-4913486823/10000000000), (18241051763/10000000000), (-2109375000000000000000/7980460144571298365443), 2⟩],
   (-376025696746875000000/497151283985638479347)⟩

theorem checked1 : input1.check 15 strip278Cell1 strip278Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨5, (139/420), (93/280), (-1/2), (-4913486823/10000000000), (18241051763/10000000000), (-2109375000000000000000/7980460144571298365443), 2⟩],
   [⟨5, (139/420), (93/280), 0, (133387427/10000000000), (18241051763/10000000000), (39062500000000000000/3990230073133894562679), 2⟩],
   (-64815076436128076762109/104241398255053229540500)⟩

theorem checked2 : input2.check 15 strip278Cell2 strip278Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip278Box0.domain 15)
  | 0 => some ⟨strip278Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip278Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip278Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip278Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip278
