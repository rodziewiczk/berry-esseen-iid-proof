module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip266From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-266.txt" 0 13
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip266 : List VerifiedPhaseBatch := [strip266From0]

end Sharp.Step16.Cover
