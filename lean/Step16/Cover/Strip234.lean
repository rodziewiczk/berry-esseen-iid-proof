module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip234From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-234.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip234From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-234.txt" 16 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip234From32 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-234.txt" 32 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip234From48 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-234.txt" 48 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip234 : List VerifiedPhaseBatch := [strip234From0, strip234From16, strip234From32, strip234From48]

end Sharp.Step16.Cover
