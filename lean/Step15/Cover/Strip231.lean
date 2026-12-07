module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip231From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-231.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip231From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-231.txt" 16 8
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip231 : List VerifiedPhaseBatch := [strip231From0, strip231From16]

end Sharp.Step15.Cover
