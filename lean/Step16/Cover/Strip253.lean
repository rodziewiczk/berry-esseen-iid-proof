module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip253From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-253.txt" 0 14
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip253 : List VerifiedPhaseBatch := [strip253From0]

end Sharp.Step16.Cover
