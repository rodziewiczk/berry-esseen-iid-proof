module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip254From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-254.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip254From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-254.txt" 16 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip254From32 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-254.txt" 32 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip254From48 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-254.txt" 48 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip254From64 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-254.txt" 64 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip254From80 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-254.txt" 80 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip254From96 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-254.txt" 96 5
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip254 : List VerifiedPhaseBatch := [strip254From0, strip254From16, strip254From32, strip254From48, strip254From64, strip254From80, strip254From96]

end Sharp.Step15.Cover
