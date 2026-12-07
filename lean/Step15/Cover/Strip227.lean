module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip227From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-227.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip227From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-227.txt" 16 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip227From32 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-227.txt" 32 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip227From48 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-227.txt" 48 7
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip227 : List VerifiedPhaseBatch := [strip227From0, strip227From16, strip227From32, strip227From48]

end Sharp.Step15.Cover
