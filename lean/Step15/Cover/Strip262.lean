module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip262From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-262.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip262From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-262.txt" 16 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip262From32 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-262.txt" 32 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip262From48 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-262.txt" 48 1
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip262 : List VerifiedPhaseBatch := [strip262From0, strip262From16, strip262From32, strip262From48]

end Sharp.Step15.Cover
