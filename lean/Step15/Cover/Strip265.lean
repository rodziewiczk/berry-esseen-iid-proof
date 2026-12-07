module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip265From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-265.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip265From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-265.txt" 16 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip265From32 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-265.txt" 32 4
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip265 : List VerifiedPhaseBatch := [strip265From0, strip265From16, strip265From32]

end Sharp.Step15.Cover
