module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip253From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-253.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip253From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-253.txt" 16 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip253From32 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-253.txt" 32 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip253From48 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-253.txt" 48 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip253From64 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-253.txt" 64 6
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip253 : List VerifiedPhaseBatch := [strip253From0, strip253From16, strip253From32, strip253From48, strip253From64]

end Sharp.Step15.Cover
