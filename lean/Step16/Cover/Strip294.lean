module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip294From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-294.txt" 0 9
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip294 : List VerifiedPhaseBatch := [strip294From0]

end Sharp.Step16.Cover
