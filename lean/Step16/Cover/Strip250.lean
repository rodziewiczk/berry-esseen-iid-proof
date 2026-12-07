module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip250From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-250.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip250From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-250.txt" 16 3
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip250 : List VerifiedPhaseBatch := [strip250From0, strip250From16]

end Sharp.Step16.Cover
