module

public import Step16.CountPlacement.Strip286

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip286

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨5, (143/420), (41/120), (-1/2), (-4809093619/10000000000), (18970737701/10000000000), (-290000000/569122131), 3⟩],
   [⟨5, (143/420), (191/560), 0, 0, (18962772337/10000000000), (-2000000000/8296212897), 2⟩, ⟨5, (191/560), (41/120), 0, 0, (18970737701/10000000000), (-140000000/569122131), 2⟩],
   (-3901456182107304996798522017398091961/5310728357779604944843750000000000000)⟩

theorem checked0 : input0.check 16 strip286Cell0 strip286Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨5, (143/420), (191/560), 0, 0, (18962772337/10000000000), (-2000000000/8296212897), 2⟩, ⟨5, (191/560), (41/120), 0, 0, (18970737701/10000000000), (-140000000/569122131), 2⟩],
   [⟨5, (143/420), (41/120), (1/4), (2479764719/10000000000), (18970737701/10000000000), (-65000000/569122131), 2⟩],
   (-936711532110763958067/1510485117920508193750)⟩

theorem checked1 : input1.check 16 strip286Cell1 strip286Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip286Box0.domain 16)
  | 0 => some ⟨strip286Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip286Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip286Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip286
