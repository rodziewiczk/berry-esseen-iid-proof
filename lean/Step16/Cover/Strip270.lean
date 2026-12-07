module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip270From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-270.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip270From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-270.txt" 16 1
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip270 : List VerifiedPhaseBatch := [strip270From0, strip270From16]

end Sharp.Step16.Cover
