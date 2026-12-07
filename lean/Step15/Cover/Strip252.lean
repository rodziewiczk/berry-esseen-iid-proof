module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip252From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-252.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip252From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-252.txt" 16 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip252From32 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-252.txt" 32 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip252From48 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-252.txt" 48 10
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip252 : List VerifiedPhaseBatch := [strip252From0, strip252From16, strip252From32, strip252From48]

end Sharp.Step15.Cover
