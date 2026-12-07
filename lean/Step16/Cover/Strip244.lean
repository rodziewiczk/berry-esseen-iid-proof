module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip244From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-244.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip244From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-244.txt" 16 11
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip244 : List VerifiedPhaseBatch := [strip244From0, strip244From16]

end Sharp.Step16.Cover
