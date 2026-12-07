module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip246From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-246.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip246From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-246.txt" 16 5
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip246 : List VerifiedPhaseBatch := [strip246From0, strip246From16]

end Sharp.Step16.Cover
