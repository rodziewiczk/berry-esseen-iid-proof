module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip233From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-233.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip233From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-233.txt" 16 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip233From32 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-233.txt" 32 10
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip233 : List VerifiedPhaseBatch := [strip233From0, strip233From16, strip233From32]

end Sharp.Eighteen.Cover
