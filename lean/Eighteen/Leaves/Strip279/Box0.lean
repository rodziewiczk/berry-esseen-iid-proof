module

public import Eighteen.CountPlacement.Strip279

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip279

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(35/32),
   [(-1/4), (10431/8192)],
   [⟨5, (93/280), (1/3), 0, (161772811/5000000000), (20000000001/10000000000), (-10000000000000000000000/19999999996136508588633), 3⟩],
   [⟨5, (93/280), (1/3), (1/4), (2810327177/10000000000), (20000000001/10000000000), (-2500000000000000000000/6666666665378836196211), 3⟩],
   (-11527410367177434805715929315082733/9485420438809619150000000000000000)⟩

theorem checked0 : input0.check 18 strip279Cell0 strip279Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(35/32),
   [0],
   [⟨5, (93/280), (1/3), (1/4), (2810327177/10000000000), (20000000001/10000000000), (-2500000000000000000000/6666666665378836196211), 3⟩],
   [⟨5, (93/280), (1/3), (1/2), (5416292901/10000000000), (20000000001/10000000000), (-5000000000000000000000/19999999996136508588633), 2⟩],
   (-2592604144080000000/3225042949195270511)⟩

theorem checked1 : input1.check 18 strip279Cell1 strip279Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨6, (93/280), (1/3), (-1/2), (-4973465149/10000000000), (20000000001/10000000000), (-5000000000000000000000/19999999996136508588633), 2⟩],
   [⟨6, (93/280), (1/3), 0, (55987723/10000000000), (20000000001/10000000000), 0, 2⟩],
   (69816250000/1706426409479)⟩

theorem checked2 : input2.check 18 strip279Cell2 strip279Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨6, (93/280), (1/3), 0, (55987723/10000000000), (20000000001/10000000000), 0, 2⟩],
   [⟨6, (93/280), (1/3), (1/4), (103607619/400000000), (20000000001/10000000000), (3906250000000000000/31250000000599786439), 2⟩],
   (2653017500000/5119279228437)⟩

theorem checked3 : input3.check 18 strip279Cell3 strip279Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(55/64),
   [0],
   [⟨6, (93/280), (1/3), (1/4), (103607619/400000000), (20000000001/10000000000), (3906250000000000000/31250000000599786439), 2⟩],
   [⟨6, (93/280), (1/3), (1/2), (2542577393/5000000000), (20000000001/10000000000), (7812500000000000000/31250000000599786439), 3⟩],
   (5096586250000/5119279228437)⟩

theorem checked4 : input4.check 18 strip279Cell4 strip279Box0.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(11/16),
   [(3/2)],
   [⟨7, (93/280), (1/3), (-1/2), (-4035080511/10000000000), (20000000001/10000000000), (7812500000000000000/31250000000599786439), 3⟩],
   [⟨7, (93/280), (1/3), 0, (46887339/312500000), (20000000001/10000000000), (15625000000000000000/31250000000599786439), 4⟩],
   (1833691476053559241/1638169353099840000)⟩

theorem checked5 : input5.check 18 strip279Cell5 strip279Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip279Box0.domain 18)
  | 0 => some ⟨strip279Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip279Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip279Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip279Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip279Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip279Cell5, input5.certify checked5⟩
  | _ => none

theorem covers0 : strip279Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip279
