module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip244From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-244.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip244From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-244.txt" 16 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip244From32 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-244.txt" 32 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip244From48 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-244.txt" 48 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip244From64 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-244.txt" 64 10
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip244 : List VerifiedPhaseBatch := [strip244From0, strip244From16, strip244From32, strip244From48, strip244From64]

end Sharp.Step15.Cover
