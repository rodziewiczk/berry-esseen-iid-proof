module

public import Step16.CountPlacement.Strip363

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip363

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(35/32),
   [],
   [⟨6, (121/280), (13/30), 0, (55368559/5000000000), (19821424997/10000000000), (-7000000000/14866068747), 3⟩],
   [⟨6, (121/280), (13/30), (1/2), (5313628561/10000000000), (19821424997/10000000000), (-3250000000/14866068747), 2⟩],
   (-20895058289722577023552064764441779/32332182732355032939453125000000000)⟩

theorem checked0 : input0.check 16 strip363Cell0 strip363Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨7, (121/280), (13/30), (-1/2), (-511234001/1000000000), (19821424997/10000000000), (-3250000000/14866068747), 2⟩],
   [⟨7, (121/280), (727/1680), 0, 0, (19353718/9765625), (31250000000000000000/812856156000203214039), 2⟩, ⟨7, (727/1680), (13/30), 0, 0, (19821424997/10000000000), (320000000000000000/9514284000002378571), 2⟩],
   (4468240000000/31768335152279)⟩

theorem checked1 : input1.check 16 strip363Cell1 strip363Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨7, (121/280), (727/1680), 0, 0, (19353718/9765625), (31250000000000000000/812856156000203214039), 2⟩, ⟨7, (727/1680), (13/30), 0, 0, (19821424997/10000000000), (320000000000000000/9514284000002378571), 2⟩],
   [⟨7, (121/280), (13/30), (1/2), (198186533/400000000), (19821424997/10000000000), (2720000000000000000/9514284000002378571), 3⟩],
   (38141744337925738993/59565628410523125000)⟩

theorem checked2 : input2.check 16 strip363Cell2 strip363Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip363Box0.domain 16)
  | 0 => some ⟨strip363Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip363Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip363Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip363Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip363
