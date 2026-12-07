module

public import Step16.CountPlacement.Strip248

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip248

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input34 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨5, (31/105), (83/280), (-1/2), (-7301211/15625000), (9133644913/5000000000), (-531250000/3995969649), 2⟩],
   [⟨5, (31/105), (83/280), 0, (108239317/2000000000), (9133644913/5000000000), (18000000000000000000000/127871028796031967757199), 2⟩],
   (759251718750/1308009307189)⟩

theorem checked34 : input34.check 16 strip248Cell34 strip248Box2.domain := by decide +kernel

def input35 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨5, (31/105), (83/280), 0, (108239317/2000000000), (9133644913/5000000000), (18000000000000000000000/127871028796031967757199), 2⟩],
   [⟨5, (31/105), (83/280), (1/4), (1547172171/5000000000), (9133644913/5000000000), (35500000000000000000000/127871028796031967757199), 3⟩],
   (222539296875/201232201106)⟩

theorem checked35 : input35.check 16 strip248Cell35 strip248Box2.domain := by decide +kernel

def input36 : CountLeafInput :=
  ⟨(25/32),
   [0],
   [⟨5, (31/105), (83/280), (1/4), (1547172171/5000000000), (9133644913/5000000000), (35500000000000000000000/127871028796031967757199), 3⟩],
   [⟨5, (31/105), (83/280), (1/2), (5552451629/10000000000), (9133644913/5000000000), (53000000000000000000000/127871028796031967757199), 3⟩],
   (2450682742879814779161/1674251913201920000000)⟩

theorem checked36 : input36.check 16 strip248Cell36 strip248Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip248Box2.domain 16)
  | 34 => some ⟨strip248Cell34, input34.certify checked34⟩
  | 35 => some ⟨strip248Cell35, input35.certify checked35⟩
  | 36 => some ⟨strip248Cell36, input36.certify checked36⟩
  | _ => none

theorem covers2 : strip248Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip248
