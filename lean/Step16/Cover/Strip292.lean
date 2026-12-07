module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip292From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-292.txt" 0 7
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip292 : List VerifiedPhaseBatch := [strip292From0]

end Sharp.Step16.Cover
