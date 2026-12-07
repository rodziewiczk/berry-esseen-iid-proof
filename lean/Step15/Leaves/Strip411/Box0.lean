module

public import Step15.CountPlacement.Strip411

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip411

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(31/32),
   [],
   [⟨7, (137/280), (823/1680), 0, 0, (19360950579/10000000000), (-1875000000000000000000/10425127232869156391339), 2⟩, ⟨7, (823/1680), (103/210), 0, 0, (19361403503/10000000000), (-3125000000000000000000/16941228063695123541339), 2⟩],
   [⟨7, (137/280), (103/210), (1/2), (317670923/625000000), (19361403503/10000000000), (312500000000000000000/4235307016772089543887), 2⟩],
   (25133850000000/97932507749219)⟩

theorem checked0 : input0.check 15 strip411Cell0 strip411Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(3/4),
   [1],
   [⟨8, (137/280), (103/210), (-1/2), (-4694663709/10000000000), (19361403503/10000000000), (312500000000000000000/4235307016772089543887), 2⟩],
   [⟨8, (137/280), (103/210), 0, (558351631/10000000000), (19361403503/10000000000), (156250000000000000000/470589668530232171543), 3⟩],
   (50689729398183964641/122415634686523750000)⟩

theorem checked1 : input1.check 15 strip411Cell1 strip411Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip411Box0.domain 15)
  | 0 => some ⟨strip411Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip411Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip411Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip411
