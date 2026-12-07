module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip223From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-223.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip223 : List VerifiedPhaseBatch := [strip223From0]

end Sharp.Step16.Cover
