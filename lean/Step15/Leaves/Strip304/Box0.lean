module

public import Step15.CountPlacement.Strip304

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip304

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨5, (38/105), (61/168), (-1/2), (-4872872213/10000000000), (9312432943/5000000000), (-66250000000000000000000/130374061189651154081157), 3⟩],
   [⟨5, (38/105), (29/80), 0, 0, (18618287381/10000000000), (-437500000000000000000/1861828737802439575391), 2⟩, ⟨5, (29/80), (61/168), 0, 0, (9312432943/5000000000), (-31250000000000000000000/130374061189651154081157), 2⟩],
   (-18481435402984054834670842353346309833/27291902465959699523000000000000000000)⟩

theorem checked0 : input0.check 15 strip304Cell0 strip304Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(61/64),
   [(-1/4), (10937/8192)],
   [⟨5, (38/105), (29/80), 0, 0, (18618287381/10000000000), (-437500000000000000000/1861828737802439575391), 2⟩, ⟨5, (29/80), (61/168), 0, 0, (9312432943/5000000000), (-31250000000000000000000/130374061189651154081157), 2⟩],
   [⟨5, (38/105), (61/168), (1/2), (5002354547/10000000000), (9312432943/5000000000), (19531250000000000000/679031568837477603867), 2⟩],
   (-171155846621816526892358097/279469081251427323115520000)⟩

theorem checked1 : input1.check 15 strip304Cell1 strip304Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip304Box0.domain 15)
  | 0 => some ⟨strip304Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip304Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip304Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip304
