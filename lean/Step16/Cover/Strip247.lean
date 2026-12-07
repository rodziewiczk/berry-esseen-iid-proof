module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip247From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-247.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip247From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-247.txt" 16 5
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip247 : List VerifiedPhaseBatch := [strip247From0, strip247From16]

end Sharp.Step16.Cover
