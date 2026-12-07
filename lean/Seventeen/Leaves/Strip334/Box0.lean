module

public import Seventeen.CountPlacement.Strip334

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip334

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨6, (167/420), (223/560), 0, 0, (20183840969/10000000000), (-13468750000000000000000/35321721688165540072599), 2⟩, ⟨6, (223/560), (67/168), 0, 0, (5047232093/2500000000), (-163750000000000000000000/423967495767186888840477), 2⟩],
   [⟨6, (167/420), (67/168), (1/2), (5106201981/10000000000), (5047232093/2500000000), (-58750000000000000000000/423967495767186888840477), 2⟩],
   (-1222465833601130849888211868317508977/2979645487321666008828125000000000000)⟩

theorem checked0 : input0.check 17 strip334Cell0 strip334Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨7, (167/420), (67/168), (-1/2), (-5077254377/10000000000), (5047232093/2500000000), (-58750000000000000000000/423967495767186888840477), 2⟩],
   [⟨7, (167/420), (67/168), 0, (48394673/10000000000), (5047232093/2500000000), (11562500000000000000000/105991873963468733550009), 2⟩],
   (28205765000000/68926296405769)⟩

theorem checked1 : input1.check 17 strip334Cell1 strip334Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨7, (167/420), (67/168), 0, (48394673/10000000000), (5047232093/2500000000), (11562500000000000000000/105991873963468733550009), 2⟩],
   [⟨7, (167/420), (67/168), (1/2), (629056623/1250000000), (5047232093/2500000000), (37812500000000000000000/105991873963468733550009), 3⟩],
   (12155008422954990411/15665067364947500000)⟩

theorem checked2 : input2.check 17 strip334Cell2 strip334Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip334Box0.domain 17)
  | 0 => some ⟨strip334Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip334Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip334Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip334Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip334
