module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip239From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-239.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip239From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-239.txt" 16 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip239From32 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-239.txt" 32 5
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip239 : List VerifiedPhaseBatch := [strip239From0, strip239From16, strip239From32]

end Sharp.Step15.Cover
