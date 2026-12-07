module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip279From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-279.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip279From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-279.txt" 16 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip279From32 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-279.txt" 32 9
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip279 : List VerifiedPhaseBatch := [strip279From0, strip279From16, strip279From32]

end Sharp.Step16.Cover
