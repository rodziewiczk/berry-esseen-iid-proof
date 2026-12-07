module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip267From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-267.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip267From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-267.txt" 16 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip267From32 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-267.txt" 32 3
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip267 : List VerifiedPhaseBatch := [strip267From0, strip267From16, strip267From32]

end Sharp.Seventeen.Cover
