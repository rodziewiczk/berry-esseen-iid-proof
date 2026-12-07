module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip288From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-288.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip288From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-288.txt" 16 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip288From32 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-288.txt" 32 10
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip288 : List VerifiedPhaseBatch := [strip288From0, strip288From16, strip288From32]

end Sharp.Step15.Cover
