module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip223From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-223.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip223From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-223.txt" 16 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip223From32 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-223.txt" 32 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip223From48 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-223.txt" 48 5
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip223 : List VerifiedPhaseBatch := [strip223From0, strip223From16, strip223From32, strip223From48]

end Sharp.Step15.Cover
