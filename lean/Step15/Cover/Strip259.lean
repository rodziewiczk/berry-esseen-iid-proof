module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip259From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-259.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip259From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-259.txt" 16 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip259From32 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-259.txt" 32 5
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip259 : List VerifiedPhaseBatch := [strip259From0, strip259From16, strip259From32]

end Sharp.Step15.Cover
