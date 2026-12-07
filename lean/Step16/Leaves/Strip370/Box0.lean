module

public import Step16.CountPlacement.Strip370

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip370

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨7, (37/84), (53/120), (-1/2), (-1023003441/2000000000), (9931711277/5000000000), (-2125000000/7448783457), 2⟩],
   [⟨7, (37/84), (1481/3360), 0, 0, (9929597341/5000000000), (-275000000/10426077207), 2⟩, ⟨7, (1481/3360), (247/560), 0, 0, (2482576401/1250000000), (-1000000000/34756069607), 2⟩, ⟨7, (247/560), (1483/3360), 0, 0, (19862020499/10000000000), (-812500000/26068901901), 2⟩, ⟨7, (1483/3360), (53/120), 0, 0, (9931711277/5000000000), (-250000000/7448783457), 2⟩],
   (-12658288482338038354517880479581233711/170341640110183736080468750000000000000)⟩

theorem checked0 : input0.check 16 strip370Cell0 strip370Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨7, (37/84), (1481/3360), 0, 0, (9929597341/5000000000), (-275000000/10426077207), 2⟩, ⟨7, (1481/3360), (247/560), 0, 0, (2482576401/1250000000), (-1000000000/34756069607), 2⟩, ⟨7, (247/560), (1483/3360), 0, 0, (19862020499/10000000000), (-812500000/26068901901), 2⟩, ⟨7, (1483/3360), (53/120), 0, 0, (9931711277/5000000000), (-250000000/7448783457), 2⟩],
   [⟨7, (37/84), (53/120), (1/2), (985581957/2000000000), (9931711277/5000000000), (13000000000000000000000/59590267668014897566917), 3⟩],
   (435203789928511166829/719430492144250000000)⟩

theorem checked1 : input1.check 16 strip370Cell1 strip370Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip370Box0.domain 16)
  | 0 => some ⟨strip370Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip370Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip370Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip370
