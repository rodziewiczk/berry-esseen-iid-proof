module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip220From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-220.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip220From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-220.txt" 16 13
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip220 : List VerifiedPhaseBatch := [strip220From0, strip220From16]

end Sharp.Step15.Cover
