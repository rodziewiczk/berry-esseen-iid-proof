module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip287From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-287.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip287From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-287.txt" 16 1
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip287 : List VerifiedPhaseBatch := [strip287From0, strip287From16]

end Sharp.Seventeen.Cover
