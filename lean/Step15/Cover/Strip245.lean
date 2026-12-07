module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip245From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-245.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip245From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-245.txt" 16 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip245From32 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-245.txt" 32 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip245From48 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-245.txt" 48 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip245 : List VerifiedPhaseBatch := [strip245From0, strip245From16, strip245From32, strip245From48]

end Sharp.Step15.Cover
