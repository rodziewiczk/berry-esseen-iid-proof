module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip273From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-273.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip273From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-273.txt" 16 7
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip273 : List VerifiedPhaseBatch := [strip273From0, strip273From16]

end Sharp.Step15.Cover
