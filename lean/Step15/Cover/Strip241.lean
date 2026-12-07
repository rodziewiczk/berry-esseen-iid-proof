module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip241From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-241.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip241From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-241.txt" 16 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip241From32 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-241.txt" 32 2
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip241 : List VerifiedPhaseBatch := [strip241From0, strip241From16, strip241From32]

end Sharp.Step15.Cover
