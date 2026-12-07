module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip387From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-387.txt" 0 3
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip387 : List VerifiedPhaseBatch := [strip387From0]

end Sharp.Seventeen.Cover
