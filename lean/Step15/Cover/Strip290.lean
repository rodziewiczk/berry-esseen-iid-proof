module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip290From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-290.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip290From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-290.txt" 16 2
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip290 : List VerifiedPhaseBatch := [strip290From0, strip290From16]

end Sharp.Step15.Cover
