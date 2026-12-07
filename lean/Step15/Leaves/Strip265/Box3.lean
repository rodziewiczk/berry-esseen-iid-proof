module

public import Step15.CountPlacement.Strip265

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip265

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input33 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨5, (53/168), (19/60), (-1/4), (-540405191/2500000000), (18016196417/10000000000), 0, 2⟩],
   [⟨5, (53/168), (19/60), 0, (220515719/5000000000), (18016196417/10000000000), (78125000000000000000/563006138111677105497), 2⟩],
   (3016062000000/5664756923141)⟩

theorem checked33 : input33.check 15 strip265Cell33 strip265Box3.domain := by decide +kernel

def input34 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨5, (53/168), (19/60), 0, (220515719/5000000000), (18016196417/10000000000), (78125000000000000000/563006138111677105497), 2⟩],
   [⟨5, (53/168), (19/60), (1/4), (1495552537/5000000000), (18016196417/10000000000), (156250000000000000000/563006138111677105497), 3⟩],
   (5831053200000/5664756923141)⟩

theorem checked34 : input34.check 15 strip265Cell34 strip265Box3.domain := by decide +kernel

def input35 : CountLeafInput :=
  ⟨(25/32),
   [0],
   [⟨5, (53/168), (19/60), (1/4), (1495552537/5000000000), (18016196417/10000000000), (156250000000000000000/563006138111677105497), 3⟩],
   [⟨5, (53/168), (19/60), (1/2), (5444991537/10000000000), (18016196417/10000000000), (78125000000000000000/187668712703892368499), 3⟩],
   (657999675827679491019/442559134620390625000)⟩

theorem checked35 : input35.check 15 strip265Cell35 strip265Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip265Box3.domain 15)
  | 33 => some ⟨strip265Cell33, input33.certify checked33⟩
  | 34 => some ⟨strip265Cell34, input34.certify checked34⟩
  | 35 => some ⟨strip265Cell35, input35.certify checked35⟩
  | _ => none

theorem covers3 : strip265Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step15.Leaves.Strip265
