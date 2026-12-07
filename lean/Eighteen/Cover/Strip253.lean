module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip253From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-253.txt" 0 12
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip253 : List VerifiedPhaseBatch := [strip253From0]

end Sharp.Eighteen.Cover
