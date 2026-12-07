module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip268From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-268.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip268From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-268.txt" 16 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip268From32 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-268.txt" 32 6
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip268 : List VerifiedPhaseBatch := [strip268From0, strip268From16, strip268From32]

end Sharp.Seventeen.Cover
