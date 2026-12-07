module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip242From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-242.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip242From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-242.txt" 16 12
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip242 : List VerifiedPhaseBatch := [strip242From0, strip242From16]

end Sharp.Step16.Cover
