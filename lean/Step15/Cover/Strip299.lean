module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip299From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-299.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip299From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-299.txt" 16 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip299From32 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-299.txt" 32 2
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip299 : List VerifiedPhaseBatch := [strip299From0, strip299From16, strip299From32]

end Sharp.Step15.Cover
