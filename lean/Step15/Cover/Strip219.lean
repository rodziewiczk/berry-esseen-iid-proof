module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip219From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-219.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip219From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-219.txt" 16 1
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip219 : List VerifiedPhaseBatch := [strip219From0, strip219From16]

end Sharp.Step15.Cover
