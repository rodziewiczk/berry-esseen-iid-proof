module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip295From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-295.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip295From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-295.txt" 16 4
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip295 : List VerifiedPhaseBatch := [strip295From0, strip295From16]

end Sharp.Step15.Cover
