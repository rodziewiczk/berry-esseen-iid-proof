module

public import Step15.CountPlacement.Strip317

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip317

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input1 : CountLeafInput :=
  ⟨(65/64),
   [0],
   [⟨5, (317/840), (53/140), (1/4), (2498441887/10000000000), (3757034219/2000000000), (-375000000000000000000/1643702470663395183671), 2⟩],
   [⟨5, (317/840), (53/140), (1/2), (510083453/1000000000), (3757034219/2000000000), (-156250000000000000000/1643702470663395183671), 2⟩],
   (-38278225270745884306278810235973586771/146011658726014730200400000000000000000)⟩

theorem checked1 : input1.check 15 strip317Cell1 strip317Box1.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨6, (317/840), (53/140), (-1/2), (-154708017/312500000), (3757034219/2000000000), (-156250000000000000000/1643702470663395183671), 2⟩],
   [⟨6, (317/840), (53/140), 0, (63378009/2500000000), (3757034219/2000000000), (78125000000000000000/456584019722973785727), 2⟩],
   (25194566739538284417/71753669823391250000)⟩

theorem checked2 : input2.check 15 strip317Cell2 strip317Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip317Box1.domain 15)
  | 1 => some ⟨strip317Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip317Cell2, input2.certify checked2⟩
  | _ => none

theorem covers1 : strip317Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip317
