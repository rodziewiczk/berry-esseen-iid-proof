module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip222From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-222.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip222From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-222.txt" 16 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip222From32 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-222.txt" 32 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip222From48 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-222.txt" 48 3
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip222 : List VerifiedPhaseBatch := [strip222From0, strip222From16, strip222From32, strip222From48]

end Sharp.Step15.Cover
