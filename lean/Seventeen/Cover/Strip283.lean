module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip283From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-283.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip283From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-283.txt" 16 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip283From32 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-283.txt" 32 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip283From48 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-283.txt" 48 12
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip283 : List VerifiedPhaseBatch := [strip283From0, strip283From16, strip283From32, strip283From48]

end Sharp.Seventeen.Cover
