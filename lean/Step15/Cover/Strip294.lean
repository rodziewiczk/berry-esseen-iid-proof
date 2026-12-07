module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip294From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-294.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip294From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-294.txt" 16 4
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip294 : List VerifiedPhaseBatch := [strip294From0, strip294From16]

end Sharp.Step15.Cover
