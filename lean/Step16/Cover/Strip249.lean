module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip249From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-249.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip249From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-249.txt" 16 9
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip249 : List VerifiedPhaseBatch := [strip249From0, strip249From16]

end Sharp.Step16.Cover
