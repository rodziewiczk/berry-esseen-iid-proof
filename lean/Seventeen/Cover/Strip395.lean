module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip395From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-395.txt" 0 2
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip395 : List VerifiedPhaseBatch := [strip395From0]

end Sharp.Seventeen.Cover
