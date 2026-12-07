module

public import Step15.CountPlacement.Strip372

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip372

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(33/32),
   [],
   [⟨6, (31/70), (149/336), 0, 0, (19240674369/10000000000), (-1140625000000000000000/3367118014532303947531), 2⟩, ⟨6, (149/336), (373/840), 0, 0, (3848656891/2000000000), (-46250000000000000000000/134702991174959772074769), 2⟩],
   [⟨6, (31/70), (373/840), (1/2), (5115049237/10000000000), (3848656891/2000000000), (-3750000000000000000000/44900997058319924024923), 2⟩],
   (-780697710138426114457822980342322893/3518438668877990377000000000000000000)⟩

theorem checked0 : input0.check 15 strip372Cell0 strip372Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(13/16),
   [(3/2)],
   [⟨7, (31/70), (373/840), (-1/2), (-4994951821/10000000000), (3848656891/2000000000), (-3750000000000000000000/44900997058319924024923), 2⟩],
   [⟨7, (31/70), (373/840), 0, (5571977/312500000), (3848656891/2000000000), (371093750000000000000/2104734237532897432203), 2⟩],
   (1840763800727971581/5338126838512000000)⟩

theorem checked1 : input1.check 15 strip372Cell1 strip372Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip372Box0.domain 15)
  | 0 => some ⟨strip372Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip372Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip372Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip372
