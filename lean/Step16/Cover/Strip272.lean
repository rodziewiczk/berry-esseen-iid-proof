module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip272From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-272.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip272From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-272.txt" 16 8
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip272 : List VerifiedPhaseBatch := [strip272From0, strip272From16]

end Sharp.Step16.Cover
