module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip226From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-226.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip226From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-226.txt" 16 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip226From32 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-226.txt" 32 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip226From48 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-226.txt" 48 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip226From64 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-226.txt" 64 4
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip226 : List VerifiedPhaseBatch := [strip226From0, strip226From16, strip226From32, strip226From48, strip226From64]

end Sharp.Step15.Cover
