module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip263From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-263.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip263From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-263.txt" 16 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip263From32 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-263.txt" 32 14
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip263 : List VerifiedPhaseBatch := [strip263From0, strip263From16, strip263From32]

end Sharp.Step15.Cover
