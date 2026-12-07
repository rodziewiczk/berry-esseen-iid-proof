module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip284From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-284.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip284From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-284.txt" 16 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip284From32 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-284.txt" 32 4
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip284 : List VerifiedPhaseBatch := [strip284From0, strip284From16, strip284From32]

end Sharp.Seventeen.Cover
