module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip319From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-319.txt" 0 10
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip319 : List VerifiedPhaseBatch := [strip319From0]

end Sharp.Step15.Cover
