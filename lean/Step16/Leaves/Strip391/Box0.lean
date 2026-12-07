module

public import Step16.CountPlacement.Strip391

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip391

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨7, (391/840), (313/672), 0, 0, (19953087697/10000000000), (-5937500000/26188427601), 2⟩, ⟨7, (313/672), (261/560), 0, 0, (9976950477/5000000000), (-4000000000/17459663333), 2⟩, ⟨7, (261/560), (1567/3360), 0, 0, (4988676769/2500000000), (-757812500/3273819129), 2⟩, ⟨7, (1567/3360), (7/15), 0, 0, (19955506063/10000000000), (-100000000/427617987), 2⟩],
   [⟨7, (391/840), (7/15), (1/2), (1005568861/2000000000), (19955506063/10000000000), (250000000000000000000/14966629548003741657387), 2⟩],
   (421291200000/5004000135601)⟩

theorem checked0 : input0.check 16 strip391Cell0 strip391Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(25/32),
   [1],
   [⟨8, (391/840), (7/15), (-1/2), (-486785543/1000000000), (19955506063/10000000000), (250000000000000000000/14966629548003741657387), 2⟩],
   [⟨8, (391/840), (7/15), 0, (353180917/10000000000), (19955506063/10000000000), (4000000000000000000000/14966629548003741657387), 3⟩],
   (62902781752422213/125100003390025000)⟩

theorem checked1 : input1.check 16 strip391Cell1 strip391Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip391Box0.domain 16)
  | 0 => some ⟨strip391Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip391Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip391Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip391
