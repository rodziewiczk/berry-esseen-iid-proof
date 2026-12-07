module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip277From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-277.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip277From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-277.txt" 16 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip277From32 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-277.txt" 32 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip277From48 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-277.txt" 48 10
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip277 : List VerifiedPhaseBatch := [strip277From0, strip277From16, strip277From32, strip277From48]

end Sharp.Seventeen.Cover
