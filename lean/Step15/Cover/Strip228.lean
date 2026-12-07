module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip228From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-228.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip228From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-228.txt" 16 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip228From32 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-228.txt" 32 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip228From48 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-228.txt" 48 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip228From64 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-228.txt" 64 1
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip228 : List VerifiedPhaseBatch := [strip228From0, strip228From16, strip228From32, strip228From48, strip228From64]

end Sharp.Step15.Cover
