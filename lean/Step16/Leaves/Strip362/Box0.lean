module

public import Step16.CountPlacement.Strip362

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip362

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(35/32),
   [],
   [⟨6, (181/420), (121/280), 0, (92139881/10000000000), (3962992067/2000000000), (-16000000000/34676180581), 3⟩],
   [⟨6, (181/420), (121/280), (1/2), (661324353/1250000000), (3962992067/2000000000), (-7250000000/34676180581), 2⟩],
   (-12951209704978747591457933640288559941419/21005445774025432835275000000000000000000)⟩

theorem checked0 : input0.check 16 strip362Cell0 strip362Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨7, (181/420), (121/280), (-1/2), (-5109853513/10000000000), (3962992067/2000000000), (-7250000000/34676180581), 2⟩],
   [⟨7, (181/420), (145/336), 0, 0, (4952921073/2500000000), (20000000000000000000000/416045370132104011342533), 2⟩, ⟨7, (145/336), (121/280), 0, 0, (3962992067/2000000000), (1500000000000000000000/34676180588008669045147), 2⟩],
   (12287660000000/71407555899563)⟩

theorem checked1 : input1.check 16 strip362Cell1 strip362Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨7, (181/420), (145/336), 0, 0, (4952921073/2500000000), (20000000000000000000000/416045370132104011342533), 2⟩, ⟨7, (145/336), (121/280), 0, 0, (3962992067/2000000000), (1500000000000000000000/34676180588008669045147), 2⟩],
   [⟨7, (181/420), (121/280), (1/2), (1240227633/2500000000), (3962992067/2000000000), (10250000000000000000000/34676180588008669045147), 3⟩],
   (460831495663602901551/714075558995630000000)⟩

theorem checked2 : input2.check 16 strip362Cell2 strip362Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip362Box0.domain 16)
  | 0 => some ⟨strip362Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip362Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip362Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip362Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip362
