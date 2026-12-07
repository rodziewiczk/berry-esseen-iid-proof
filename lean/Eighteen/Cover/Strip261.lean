module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip261From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-261.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip261From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-261.txt" 16 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip261From32 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-261.txt" 32 7
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip261 : List VerifiedPhaseBatch := [strip261From0, strip261From16, strip261From32]

end Sharp.Eighteen.Cover
