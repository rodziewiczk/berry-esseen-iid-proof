module

public import Seventeen.CountPlacement.Strip304

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip304

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(73/64),
   [(-1/8), (12179/8192)],
   [⟨5, (38/105), (61/168), 0, (120369597/2500000000), (19827683841/10000000000), (-246250000000000000000000/416381360626322208087201), 3⟩],
   [⟨5, (38/105), (61/168), (1/2), (5628337967/10000000000), (19827683841/10000000000), (-141250000000000000000000/416381360626322208087201), 3⟩],
   (-966321459693659759324682075760122330387/923969726735448433205000000000000000000)⟩

theorem checked0 : input0.check 17 strip304Cell0 strip304Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨6, (38/105), (61/168), (-1/2), (-2521197493/5000000000), (19827683841/10000000000), (-141250000000000000000000/416381360626322208087201), 3⟩],
   [⟨6, (38/105), (29/80), 0, 0, (2477585061/1250000000), (-162500000000000000000/1982068048468791168721), 2⟩, ⟨6, (29/80), (61/168), 0, 0, (19827683841/10000000000), (-1250000000000000000000/14357977952631800278869), 2⟩],
   (-45561562303687500000/184793945347089686641)⟩

theorem checked1 : input1.check 17 strip304Cell1 strip304Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(29/32),
   [(-3/8), (285/256)],
   [⟨6, (38/105), (29/80), 0, 0, (2477585061/1250000000), (-162500000000000000000/1982068048468791168721), 2⟩, ⟨6, (29/80), (61/168), 0, 0, (19827683841/10000000000), (-1250000000000000000000/14357977952631800278869), 2⟩],
   [⟨6, (38/105), (61/168), (1/2), (4951624527/10000000000), (19827683841/10000000000), (17187500000000000000000/104095340178252103384683), 2⟩],
   (637073281250/1019570013027)⟩

theorem checked2 : input2.check 17 strip304Cell2 strip304Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(23/32),
   [(3/2)],
   [⟨7, (38/105), (61/168), (-1/2), (-4444229897/10000000000), (19827683841/10000000000), (17187500000000000000000/104095340178252103384683), 2⟩],
   [⟨7, (38/105), (61/168), 0, (987163769/10000000000), (19827683841/10000000000), (43437500000000000000000/104095340178252103384683), 3⟩],
   (17635614013070612097/18125689120480000000)⟩

theorem checked3 : input3.check 17 strip304Cell3 strip304Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip304Box0.domain 17)
  | 0 => some ⟨strip304Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip304Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip304Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip304Cell3, input3.certify checked3⟩
  | _ => none

theorem covers0 : strip304Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip304
