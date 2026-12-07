module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip276From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-276.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip276From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-276.txt" 16 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip276From32 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-276.txt" 32 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip276From48 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-276.txt" 48 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip276From64 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-276.txt" 64 6
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip276 : List VerifiedPhaseBatch := [strip276From0, strip276From16, strip276From32, strip276From48, strip276From64]

end Sharp.Seventeen.Cover
