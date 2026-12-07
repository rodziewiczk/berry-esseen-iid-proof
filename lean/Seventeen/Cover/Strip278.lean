module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip278From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-278.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip278From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-278.txt" 16 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip278From32 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-278.txt" 32 3
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip278 : List VerifiedPhaseBatch := [strip278From0, strip278From16, strip278From32]

end Sharp.Seventeen.Cover
