module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip232From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-232.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip232From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-232.txt" 16 7
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip232 : List VerifiedPhaseBatch := [strip232From0, strip232From16]

end Sharp.Step15.Cover
