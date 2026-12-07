module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip297From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-297.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip297From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-297.txt" 16 2
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip297 : List VerifiedPhaseBatch := [strip297From0, strip297From16]

end Sharp.Step15.Cover
