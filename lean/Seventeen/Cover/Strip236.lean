module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip236From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-236.txt" 0 9
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip236 : List VerifiedPhaseBatch := [strip236From0]

end Sharp.Seventeen.Cover
