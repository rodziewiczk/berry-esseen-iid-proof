module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip274From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-274.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip274From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-274.txt" 16 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip274From32 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-274.txt" 32 2
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip274 : List VerifiedPhaseBatch := [strip274From0, strip274From16, strip274From32]

end Sharp.Step16.Cover
