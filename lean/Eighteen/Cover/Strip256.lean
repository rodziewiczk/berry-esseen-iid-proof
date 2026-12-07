module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip256From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-256.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip256From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-256.txt" 16 15
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip256 : List VerifiedPhaseBatch := [strip256From0, strip256From16]

end Sharp.Eighteen.Cover
