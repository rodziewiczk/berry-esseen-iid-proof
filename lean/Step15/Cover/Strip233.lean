module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip233From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-233.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip233From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-233.txt" 16 8
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip233 : List VerifiedPhaseBatch := [strip233From0, strip233From16]

end Sharp.Step15.Cover
