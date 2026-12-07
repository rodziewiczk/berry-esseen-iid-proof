module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip264From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-264.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip264From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-264.txt" 16 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip264From32 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-264.txt" 32 3
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip264 : List VerifiedPhaseBatch := [strip264From0, strip264From16, strip264From32]

end Sharp.Step15.Cover
