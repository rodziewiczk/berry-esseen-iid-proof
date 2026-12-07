module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip248From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-248.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip248From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-248.txt" 16 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip248From32 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-248.txt" 32 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip248From48 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-248.txt" 48 5
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip248 : List VerifiedPhaseBatch := [strip248From0, strip248From16, strip248From32, strip248From48]

end Sharp.Step15.Cover
