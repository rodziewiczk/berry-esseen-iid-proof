module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip238From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-238.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip238From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-238.txt" 16 15
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip238 : List VerifiedPhaseBatch := [strip238From0, strip238From16]

end Sharp.Step16.Cover
