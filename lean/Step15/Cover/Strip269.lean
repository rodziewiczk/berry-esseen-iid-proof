module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip269From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-269.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip269From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-269.txt" 16 4
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip269 : List VerifiedPhaseBatch := [strip269From0, strip269From16]

end Sharp.Step15.Cover
