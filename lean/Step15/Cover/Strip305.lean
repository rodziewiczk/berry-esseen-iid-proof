module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip305From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-305.txt" 0 9
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip305 : List VerifiedPhaseBatch := [strip305From0]

end Sharp.Step15.Cover
