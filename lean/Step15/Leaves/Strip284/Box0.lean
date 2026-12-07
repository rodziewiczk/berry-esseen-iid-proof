module

public import Step15.CountPlacement.Strip284

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip284

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(55/64),
   [1],
   [⟨5, (71/210), (19/56), (-3/4), (-7295728041/10000000000), (9168647359/5000000000), (-3671875000000000000000/8022566437168624935629), 3⟩],
   [⟨5, (71/210), (19/56), (-1/2), (-2470985857/5000000000), (9168647359/5000000000), (-2578125000000000000000/8022566437168624935629), 2⟩],
   (-4193573404290989771666431335207851/4582287890872408103750000000000000)⟩

theorem checked0 : input0.check 15 strip284Cell0 strip284Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨5, (71/210), (19/56), (-1/2), (-2470985857/5000000000), (9168647359/5000000000), (-2578125000000000000000/8022566437168624935629), 2⟩],
   [⟨5, (71/210), (19/56), 0, (19370867/5000000000), (9168647359/5000000000), (-390625000000000000000/8022566437168624935629), 2⟩],
   (-1783233780206620320814501/2932664250158341186400000)⟩

theorem checked1 : input1.check 15 strip284Cell1 strip284Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip284Box0.domain 15)
  | 0 => some ⟨strip284Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip284Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip284Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip284
