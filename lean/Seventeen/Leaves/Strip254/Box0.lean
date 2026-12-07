module

public import Seventeen.CountPlacement.Strip254

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip254

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(73/64),
   [0],
   [⟨4, (127/420), (17/56), (1/4), (1619740459/5000000000), (9479014819/5000000000), (-63750000000000000000000/132706207445496852116873), 3⟩],
   [⟨4, (127/420), (17/56), (1/2), (1171128227/2000000000), (9479014819/5000000000), (-46250000000000000000000/132706207445496852116873), 2⟩],
   (-4489498820178915047520813018326391139/3935575750856107440390625000000000000)⟩

theorem checked0 : input0.check 17 strip254Cell0 strip254Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨5, (127/420), (17/56), (-1/2), (-4808129481/10000000000), (9479014819/5000000000), (-46250000000000000000000/132706207445496852116873), 2⟩],
   [⟨5, (127/420), (17/56), 0, (63585471/5000000000), (9479014819/5000000000), (-11250000000000000000000/132706207445496852116873), 2⟩],
   (-807870026807652766532282631/1279534388118337651019800000)⟩

theorem checked1 : input1.check 17 strip254Cell1 strip254Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip254Box0.domain 17)
  | 0 => some ⟨strip254Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip254Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip254Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip254
