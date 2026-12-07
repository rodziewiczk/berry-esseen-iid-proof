module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip364From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-364.txt" 0 3
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip364 : List VerifiedPhaseBatch := [strip364From0]

end Sharp.Seventeen.Cover
