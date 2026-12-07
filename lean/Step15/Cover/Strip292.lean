module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip292From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-292.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip292From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-292.txt" 16 3
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip292 : List VerifiedPhaseBatch := [strip292From0, strip292From16]

end Sharp.Step15.Cover
