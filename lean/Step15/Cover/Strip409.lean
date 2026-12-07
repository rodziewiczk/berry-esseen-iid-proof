module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip409From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-409.txt" 0 2
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip409 : List VerifiedPhaseBatch := [strip409From0]

end Sharp.Step15.Cover
