module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip251From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-251.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip251From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-251.txt" 16 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip251From32 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-251.txt" 32 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip251From48 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-251.txt" 48 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip251From64 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-251.txt" 64 5
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip251 : List VerifiedPhaseBatch := [strip251From0, strip251From16, strip251From32, strip251From48, strip251From64]

end Sharp.Step15.Cover
