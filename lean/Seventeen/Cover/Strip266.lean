module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip266From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-266.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip266From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-266.txt" 16 2
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip266 : List VerifiedPhaseBatch := [strip266From0, strip266From16]

end Sharp.Seventeen.Cover
