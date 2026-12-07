module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip235From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-235.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip235From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-235.txt" 16 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip235From32 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-235.txt" 32 11
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip235 : List VerifiedPhaseBatch := [strip235From0, strip235From16, strip235From32]

end Sharp.Step15.Cover
