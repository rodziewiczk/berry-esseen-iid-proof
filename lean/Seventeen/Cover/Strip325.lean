module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip325From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-325.txt" 0 4
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip325 : List VerifiedPhaseBatch := [strip325From0]

end Sharp.Seventeen.Cover
