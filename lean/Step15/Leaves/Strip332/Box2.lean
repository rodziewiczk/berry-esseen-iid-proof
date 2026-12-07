module

public import Step15.CountPlacement.Strip332

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip332

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input4 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨6, (83/210), (19/48), 0, 0, (947000473/500000000), (3906250000000000000/118375059140201642427), 2⟩, ⟨6, (19/48), (111/280), 0, 0, (2368113169/1250000000), (39062500000000000000/1381399348794935397669), 2⟩],
   [⟨6, (83/210), (111/280), (1/2), (2498593743/5000000000), (2368113169/1250000000), (1210937500000000000000/4144198046384806193007), 3⟩],
   (1552211669998237179393/2061405433990640000000)⟩

theorem checked4 : input4.check 15 strip332Cell4 strip332Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip332Box2.domain 15)
  | 4 => some ⟨strip332Cell4, input4.certify checked4⟩
  | _ => none

theorem covers2 : strip332Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip332
