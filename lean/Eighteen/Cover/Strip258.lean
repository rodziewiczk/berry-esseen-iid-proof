module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip258From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-258.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip258From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-258.txt" 16 3
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip258 : List VerifiedPhaseBatch := [strip258From0, strip258From16]

end Sharp.Eighteen.Cover
