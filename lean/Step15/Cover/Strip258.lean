module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip258From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-258.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip258From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-258.txt" 16 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip258From32 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-258.txt" 32 12
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip258 : List VerifiedPhaseBatch := [strip258From0, strip258From16, strip258From32]

end Sharp.Step15.Cover
