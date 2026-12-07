module

public import Step16.CountPlacement.Strip351

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip351

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(33/32),
   [],
   [⟨6, (117/280), (703/1680), 0, 0, (19732206601/10000000000), (-10000000/28381941), 2⟩, ⟨6, (703/1680), (44/105), 0, 0, (19736127767/10000000000), (-37000000000/103614670761), 2⟩],
   [⟨6, (117/280), (44/105), (1/2), (1270912557/2500000000), (19736127767/10000000000), (-10750000000/103614670761), 2⟩],
   (-512442776207652652282593446003461371/1767462996506427372125000000000000000)⟩

theorem checked0 : input0.check 16 strip351Cell0 strip351Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨7, (117/280), (44/105), (-1/2), (-5042354777/10000000000), (19736127767/10000000000), (-10750000000/103614670761), 2⟩],
   [⟨7, (117/280), (44/105), 0, (115189897/10000000000), (19736127767/10000000000), (31000000000000000000000/207229341564051807335391), 2⟩],
   (49150640000000/94059392143509)⟩

theorem checked1 : input1.check 16 strip351Cell1 strip351Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨7, (117/280), (44/105), 0, (115189897/10000000000), (19736127767/10000000000), (31000000000000000000000/207229341564051807335391), 2⟩],
   [⟨7, (117/280), (44/105), (1/2), (1268675171/2500000000), (19736127767/10000000000), (83500000000000000000000/207229341564051807335391), 3⟩],
   (16542574299633848683/23514848035877250000)⟩

theorem checked2 : input2.check 16 strip351Cell2 strip351Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip351Box0.domain 16)
  | 0 => some ⟨strip351Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip351Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip351Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip351Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip351
