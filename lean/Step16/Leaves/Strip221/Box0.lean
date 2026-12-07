module

public import Step16.CountPlacement.Strip221

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip221

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(7/8),
   [(3/2)],
   [⟨4, (221/840), (37/140), (-3/4), (-1693131017/2500000000), (8819042477/5000000000), (-8562500000/15433324333), 3⟩],
   [⟨4, (221/840), (37/140), (-1/2), (-1130363277/2500000000), (8819042477/5000000000), (-6375000000/15433324333), 3⟩],
   (-37981665314504053635430444495105503299/28584312540109130304296875000000000000)⟩

theorem checked0 : input0.check 16 strip221Cell0 strip221Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(7/8),
   [1],
   [⟨4, (221/840), (37/140), (-1/2), (-1130363277/2500000000), (8819042477/5000000000), (-6375000000/15433324333), 3⟩],
   [⟨4, (221/840), (37/140), (-3/8), (-3342632409/10000000000), (8819042477/5000000000), (-5281250000/15433324333), 3⟩],
   (-4804598650300000000/4304461182510551387)⟩

theorem checked1 : input1.check 16 strip221Cell1 strip221Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨4, (221/840), (37/140), (-3/8), (-3342632409/10000000000), (8819042477/5000000000), (-5281250000/15433324333), 3⟩],
   [⟨4, (221/840), (37/140), (-1/4), (-213488651/1000000000), (8819042477/5000000000), (-4187500000/15433324333), 2⟩],
   (-5084312356137500000/5628910777129182583)⟩

theorem checked2 : input2.check 16 strip221Cell2 strip221Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨4, (221/840), (37/140), (-1/4), (-213488651/1000000000), (8819042477/5000000000), (-4187500000/15433324333), 2⟩],
   [⟨4, (221/840), (37/140), 0, (344627053/10000000000), (8819042477/5000000000), (-2000000000/15433324333), 2⟩],
   (-308074233884325518411361/430446118251055138700000)⟩

theorem checked3 : input3.check 16 strip221Cell3 strip221Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip221Box0.domain 16)
  | 0 => some ⟨strip221Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip221Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip221Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip221Cell3, input3.certify checked3⟩
  | _ => none

theorem covers0 : strip221Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip221
