module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip229From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-229.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip229From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-229.txt" 16 8
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip229 : List VerifiedPhaseBatch := [strip229From0, strip229From16]

end Sharp.Step16.Cover
