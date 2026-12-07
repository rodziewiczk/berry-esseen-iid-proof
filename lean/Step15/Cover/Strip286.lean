module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip286From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-286.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip286From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-286.txt" 16 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip286From32 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-286.txt" 32 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip286From48 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-286.txt" 48 4
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip286 : List VerifiedPhaseBatch := [strip286From0, strip286From16, strip286From32, strip286From48]

end Sharp.Step15.Cover
