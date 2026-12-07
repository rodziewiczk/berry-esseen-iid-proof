module

public import Step16.CountPlacement.Strip358

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip358

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(69/64),
   [],
   [⟨6, (179/420), (359/840), 0, (24463971/10000000000), (3957586933/2000000000), (-22000000000/51943328493), 3⟩],
   [⟨6, (179/420), (359/840), (1/2), (5205579511/10000000000), (3957586933/2000000000), (-8875000000/51943328493), 2⟩],
   (-58504713792692141242619259648939574011/117535799988738147216500000000000000000)⟩

theorem checked0 : input0.check 16 strip358Cell0 strip358Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨7, (179/420), (359/840), (-1/2), (-2546979711/5000000000), (3957586933/2000000000), (-8875000000/51943328493), 2⟩],
   [⟨7, (179/420), (359/840), 0, (820409/2500000000), (3957586933/2000000000), (34000000000000000000000/415546628028103886657007), 2⟩],
   (63672420000000/213331909123747)⟩

theorem checked1 : input1.check 16 strip358Cell1 strip358Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨7, (179/420), (359/840), 0, (820409/2500000000), (3957586933/2000000000), (34000000000000000000000/415546628028103886657007), 2⟩],
   [⟨7, (179/420), (359/840), (1/2), (499261/1000000), (3957586933/2000000000), (139000000000000000000000/415546628028103886657007), 3⟩],
   (71055893138385609783/106665954561873500000)⟩

theorem checked2 : input2.check 16 strip358Cell2 strip358Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip358Box0.domain 16)
  | 0 => some ⟨strip358Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip358Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip358Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip358Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip358
