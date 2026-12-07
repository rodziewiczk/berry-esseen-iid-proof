module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip241From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-241.txt" 0 10
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip241 : List VerifiedPhaseBatch := [strip241From0]

end Sharp.Seventeen.Cover
