module

public import Seventeen.CountPlacement.Strip409

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip409

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨8, (409/840), (39/80), 0, 0, (20609084769/10000000000), (-575000000000000000000/4121816953076819032267), 2⟩, ⟨8, (39/80), (41/84), 0, 0, (20609683897/10000000000), (-12500000000000000000000/86560672354222724983941), 2⟩],
   [⟨8, (409/840), (41/84), (1/2), (5015161071/10000000000), (20609683897/10000000000), (10625000000000000000000/108200840464450953322887), 2⟩],
   (104445110000000/293697551867329)⟩

theorem checked0 : input0.check 17 strip409Cell0 strip409Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(49/64),
   [1],
   [⟨9, (409/840), (41/84), (-1/2), (-4715074763/10000000000), (20609683897/10000000000), (10625000000000000000000/108200840464450953322887), 2⟩],
   [⟨9, (409/840), (41/84), 0, (66352179/1250000000), (20609683897/10000000000), (36875000000000000000000/108200840464450953322887), 3⟩],
   (2404078615064091/5873951037346580)⟩

theorem checked1 : input1.check 17 strip409Cell1 strip409Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip409Box0.domain 17)
  | 0 => some ⟨strip409Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip409Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip409Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip409
