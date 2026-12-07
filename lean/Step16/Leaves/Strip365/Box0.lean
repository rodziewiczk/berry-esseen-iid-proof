module

public import Step16.CountPlacement.Strip365

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip365

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(71/64),
   [],
   [⟨6, (73/168), (61/140), 0, (149976829/10000000000), (991700251/500000000), (-8500000000/17354754389), 3⟩],
   [⟨6, (73/168), (61/140), (1/2), (2680931661/5000000000), (991700251/500000000), (-4125000000/17354754389), 2⟩],
   (-391538842740187167870588475887416233/554788178211083845703125000000000000)⟩

theorem checked0 : input0.check 16 strip365Cell0 strip365Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨7, (73/168), (61/140), (-1/2), (-319722679/625000000), (991700251/500000000), (-4125000000/17354754389), 2⟩],
   [⟨7, (73/168), (731/1680), 0, 0, (9915451821/5000000000), (8000000000000000000000/416448976524104112244131), 2⟩, ⟨7, (731/1680), (61/140), 0, 0, (991700251/500000000), (400000000000000000000/27767607028006941901757), 2⟩],
   (2792650000/35808751831)⟩

theorem checked1 : input1.check 16 strip365Cell1 strip365Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨7, (73/168), (731/1680), 0, 0, (9915451821/5000000000), (8000000000000000000000/416448976524104112244131), 2⟩, ⟨7, (731/1680), (61/140), 0, 0, (991700251/500000000), (400000000000000000000/27767607028006941901757), 2⟩],
   [⟨7, (73/168), (61/140), (1/2), (4944151961/10000000000), (991700251/500000000), (7400000000000000000000/27767607028006941901757), 3⟩],
   (1100365881775116831/1746768382000000000)⟩

theorem checked2 : input2.check 16 strip365Cell2 strip365Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip365Box0.domain 16)
  | 0 => some ⟨strip365Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip365Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip365Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip365Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip365
