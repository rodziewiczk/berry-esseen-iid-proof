module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip293From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-293.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip293From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-293.txt" 16 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip293From32 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-293.txt" 32 6
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip293 : List VerifiedPhaseBatch := [strip293From0, strip293From16, strip293From32]

end Sharp.Step15.Cover
