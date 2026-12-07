module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip240From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-240.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip240From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-240.txt" 16 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip240From32 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-240.txt" 32 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip240From48 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-240.txt" 48 11
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip240 : List VerifiedPhaseBatch := [strip240From0, strip240From16, strip240From32, strip240From48]

end Sharp.Step15.Cover
