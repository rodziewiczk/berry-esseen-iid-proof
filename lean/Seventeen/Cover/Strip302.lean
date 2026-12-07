module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip302From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-302.txt" 0 5
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip302 : List VerifiedPhaseBatch := [strip302From0]

end Sharp.Seventeen.Cover
