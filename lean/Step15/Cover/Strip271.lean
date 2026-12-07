module

public import Sharp.PhaseFile

@[expose] public section

namespace Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip271From0 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-271.txt" 0 16
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip271From16 : VerifiedPhaseBatch where
  rows := phase_chunk% "../cover-data/strip-271.txt" 16 3
  checked := by apply List.all_eq_true.mp; decide +kernel

def strip271 : List VerifiedPhaseBatch := [strip271From0, strip271From16]

end Sharp.Step15.Cover
