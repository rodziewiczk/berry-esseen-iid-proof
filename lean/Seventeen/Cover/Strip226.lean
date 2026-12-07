module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip226From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-226.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip226From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-226.txt" 16 1
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip226 : List VerifiedPhaseBatch := [strip226From0, strip226From16]

end Sharp.Seventeen.Cover
