module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip260From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-260.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip260From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-260.txt" 16 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip260From32 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-260.txt" 32 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip260From48 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-260.txt" 48 3
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip260 : List VerifiedPhaseBatch := [strip260From0, strip260From16, strip260From32, strip260From48]

end Sharp.Step15.Cover
