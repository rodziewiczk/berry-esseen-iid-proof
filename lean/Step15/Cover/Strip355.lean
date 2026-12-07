module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip355From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-355.txt" 0 4
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip355 : List VerifiedPhaseBatch := [strip355From0]

end Sharp.Step15.Cover
