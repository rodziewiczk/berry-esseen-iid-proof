module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip250From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-250.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip250From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-250.txt" 16 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip250From32 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-250.txt" 32 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip250From48 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-250.txt" 48 5
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip250 : List VerifiedPhaseBatch := [strip250From0, strip250From16, strip250From32, strip250From48]

end Sharp.Step15.Cover
