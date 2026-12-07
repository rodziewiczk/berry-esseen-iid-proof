module

public import Step16.CountPlacement.Strip364

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip364

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(71/64),
   [],
   [⟨6, (13/30), (73/168), 0, (32503619/2500000000), (4956943297/2500000000), (-781250000/1626497019), 3⟩],
   [⟨6, (13/30), (73/168), (1/2), (2668691557/5000000000), (4956943297/2500000000), (-371093750/1626497019), 2⟩],
   (-223465445040182754788623148453442439/330564031009590291600000000000000000)⟩

theorem checked0 : input0.check 16 strip364Cell0 strip364Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨7, (13/30), (73/168), (-1/2), (-5114241611/10000000000), (4956943297/2500000000), (-371093750/1626497019), 2⟩],
   [⟨7, (13/30), (243/560), 0, 0, (4956153411/2500000000), (4000000000000000000000/138772295508034693073877), 2⟩, ⟨7, (243/560), (73/168), 0, 0, (4956943297/2500000000), (10000000000000000000000/416383236948104095809237), 2⟩],
   (119685000000/1095133731029)⟩

theorem checked1 : input1.check 16 strip364Cell1 strip364Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨7, (13/30), (243/560), 0, 0, (4956153411/2500000000), (4000000000000000000000/138772295508034693073877), 2⟩, ⟨7, (243/560), (73/168), 0, 0, (4956943297/2500000000), (10000000000000000000000/416383236948104095809237), 2⟩],
   [⟨7, (13/30), (73/168), (1/2), (77329351/156250000), (4956943297/2500000000), (115000000000000000000000/416383236948104095809237), 3⟩],
   (6954590883879457929/10951337310290000000)⟩

theorem checked2 : input2.check 16 strip364Cell2 strip364Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip364Box0.domain 16)
  | 0 => some ⟨strip364Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip364Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip364Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip364Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip364
