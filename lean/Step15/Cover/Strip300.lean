module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip300From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-300.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip300From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-300.txt" 16 5
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip300 : List VerifiedPhaseBatch := [strip300From0, strip300From16]

end Sharp.Step15.Cover
