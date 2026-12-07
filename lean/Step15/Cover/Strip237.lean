module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip237From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-237.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip237From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-237.txt" 16 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip237From32 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-237.txt" 32 12
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip237 : List VerifiedPhaseBatch := [strip237From0, strip237From16, strip237From32]

end Sharp.Step15.Cover
