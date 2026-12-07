module

public import Step15.CountPlacement.Strip396

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip396

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨7, (33/70), (397/840), (-1/2), (-5056305203/10000000000), (19335858533/10000000000), (-2750000000000000000000/9023400647776664264003), 2⟩],
   [⟨7, (33/70), (793/1680), 0, 0, (9667290199/5000000000), (-703125000000000000000/16917757846584842660651), 2⟩, ⟨7, (793/1680), (397/840), 0, 0, (19335858533/10000000000), (-1250000000000000000000/27070201943329992792009), 2⟩],
   (-2012420722341319225528381236946005291/17983346758873514334800000000000000000)⟩

theorem checked0 : input0.check 15 strip396Cell0 strip396Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨7, (33/70), (793/1680), 0, 0, (9667290199/5000000000), (-703125000000000000000/16917757846584842660651), 2⟩, ⟨7, (793/1680), (397/840), 0, 0, (19335858533/10000000000), (-1250000000000000000000/27070201943329992792009), 2⟩],
   [⟨7, (33/70), (397/840), (1/2), (4991469859/10000000000), (19335858533/10000000000), (449218750000000000000/2114859527246809294749), 3⟩],
   (5954796225123191957/12190049004078000000)⟩

theorem checked1 : input1.check 15 strip396Cell1 strip396Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip396Box0.domain 15)
  | 0 => some ⟨strip396Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip396Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip396Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip396
