module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip281From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-281.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip281From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-281.txt" 16 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip281From32 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-281.txt" 32 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip281From48 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-281.txt" 48 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip281From64 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-281.txt" 64 4
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip281 : List VerifiedPhaseBatch := [strip281From0, strip281From16, strip281From32, strip281From48, strip281From64]

end Sharp.Seventeen.Cover
