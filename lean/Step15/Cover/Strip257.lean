module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip257From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-257.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip257From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-257.txt" 16 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip257From32 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-257.txt" 32 8
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip257 : List VerifiedPhaseBatch := [strip257From0, strip257From16, strip257From32]

end Sharp.Step15.Cover
