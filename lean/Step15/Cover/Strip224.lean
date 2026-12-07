module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip224From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-224.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip224From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-224.txt" 16 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip224From32 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-224.txt" 32 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip224From48 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-224.txt" 48 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip224From64 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-224.txt" 64 10
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip224 : List VerifiedPhaseBatch := [strip224From0, strip224From16, strip224From32, strip224From48, strip224From64]

end Sharp.Step15.Cover
