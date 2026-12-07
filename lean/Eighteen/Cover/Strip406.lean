module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip406From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-406.txt" 0 2
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip406 : List VerifiedPhaseBatch := [strip406From0]

end Sharp.Eighteen.Cover
