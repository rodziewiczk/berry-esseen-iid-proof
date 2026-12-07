module

public import Step15.CountPlacement.Strip307

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip307

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨5, (307/840), (11/30), (-1/2), (-2420987693/5000000000), (18663690239/10000000000), (-5000000000000000000000/9331845118928256668143), 3⟩],
   [⟨5, (307/840), (41/112), 0, 0, (9328648169/5000000000), (-85937500000000000000/326502685904433970617), 2⟩, ⟨5, (41/112), (11/30), 0, 0, (18663690239/10000000000), (-2500000000000000000000/9331845118928256668143), 2⟩],
   (-244953228614310495644502790020951/321150587461219224800000000000000)⟩

theorem checked0 : input0.check 15 strip307Cell0 strip307Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(31/32),
   [(-1/4), (2717/2048)],
   [⟨5, (307/840), (41/112), 0, 0, (9328648169/5000000000), (-85937500000000000000/326502685904433970617), 2⟩, ⟨5, (41/112), (11/30), 0, 0, (18663690239/10000000000), (-2500000000000000000000/9331845118928256668143), 2⟩],
   [⟨5, (307/840), (11/30), (1/2), (78355951/156250000), (18663690239/10000000000), 0, 2⟩],
   (-1744575757812691101733347/2867415959475171650000000)⟩

theorem checked1 : input1.check 15 strip307Cell1 strip307Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip307Box0.domain 15)
  | 0 => some ⟨strip307Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip307Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip307Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip307
