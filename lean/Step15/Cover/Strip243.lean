module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip243From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-243.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip243From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-243.txt" 16 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip243From32 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-243.txt" 32 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip243From48 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-243.txt" 48 2
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip243 : List VerifiedPhaseBatch := [strip243From0, strip243From16, strip243From32, strip243From48]

end Sharp.Step15.Cover
