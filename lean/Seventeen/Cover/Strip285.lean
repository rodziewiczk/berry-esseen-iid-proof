module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip285From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-285.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip285From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-285.txt" 16 9
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip285 : List VerifiedPhaseBatch := [strip285From0, strip285From16]

end Sharp.Seventeen.Cover
