module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip275From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-275.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip275From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-275.txt" 16 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip275From32 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-275.txt" 32 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip275From48 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-275.txt" 48 1
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip275 : List VerifiedPhaseBatch := [strip275From0, strip275From16, strip275From32, strip275From48]

end Sharp.Step16.Cover
