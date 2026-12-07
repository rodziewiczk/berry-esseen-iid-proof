module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip221From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-221.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip221From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-221.txt" 16 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip221From32 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-221.txt" 32 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip221From48 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-221.txt" 48 13
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip221 : List VerifiedPhaseBatch := [strip221From0, strip221From16, strip221From32, strip221From48]

end Sharp.Step15.Cover
