module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip225From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-225.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip225From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-225.txt" 16 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip225From32 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-225.txt" 32 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip225From48 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-225.txt" 48 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip225From64 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-225.txt" 64 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip225From80 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-225.txt" 80 4
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip225 : List VerifiedPhaseBatch := [strip225From0, strip225From16, strip225From32, strip225From48, strip225From64, strip225From80]

end Sharp.Step16.Cover
