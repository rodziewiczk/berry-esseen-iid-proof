module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip351From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-351.txt" 0 3
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip351 : List VerifiedPhaseBatch := [strip351From0]

end Sharp.Seventeen.Cover
