module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip238From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-238.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip238From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-238.txt" 16 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip238From32 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-238.txt" 32 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip238From48 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-238.txt" 48 13
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip238 : List VerifiedPhaseBatch := [strip238From0, strip238From16, strip238From32, strip238From48]

end Sharp.Step15.Cover
