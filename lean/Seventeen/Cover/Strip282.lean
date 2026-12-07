module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip282From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-282.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip282From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-282.txt" 16 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip282From32 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-282.txt" 32 6
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip282 : List VerifiedPhaseBatch := [strip282From0, strip282From16, strip282From32]

end Sharp.Seventeen.Cover
