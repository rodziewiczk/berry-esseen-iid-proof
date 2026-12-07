module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip228From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-228.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip228From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-228.txt" 16 15
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip228 : List VerifiedPhaseBatch := [strip228From0, strip228From16]

end Sharp.Step16.Cover
