module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip276From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-276.txt" 0 8
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip276 : List VerifiedPhaseBatch := [strip276From0]

end Sharp.Eighteen.Cover
