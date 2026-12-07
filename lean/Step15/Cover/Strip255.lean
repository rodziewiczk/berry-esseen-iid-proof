module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip255From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-255.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip255From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-255.txt" 16 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip255From32 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-255.txt" 32 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip255From48 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-255.txt" 48 4
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip255 : List VerifiedPhaseBatch := [strip255From0, strip255From16, strip255From32, strip255From48]

end Sharp.Step15.Cover
