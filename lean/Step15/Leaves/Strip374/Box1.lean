module

public import Step15.CountPlacement.Strip374

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip374

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(13/16),
   [(3/2)],
   [⟨7, (187/420), (25/56), (-1/2), (-100241131/200000000), (9626722613/5000000000), (-13750000000000000000000/134774116577621190526269), 2⟩],
   [⟨7, (187/420), (25/56), 0, (72602743/5000000000), (9626722613/5000000000), (332031250000000000000/2105845571949482382453), 2⟩],
   (56551162500000/108272210939101)⟩

theorem checked2 : input2.check 15 strip374Cell2 strip374Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(13/16),
   [0],
   [⟨7, (187/420), (25/56), 0, (72602743/5000000000), (9626722613/5000000000), (332031250000000000000/2105845571949482382453), 2⟩],
   [⟨7, (187/420), (25/56), (1/2), (5089458213/10000000000), (9626722613/5000000000), (97656250000000000000/233982841327720264717), 3⟩],
   (120420412978434347961/216544421878202000000)⟩

theorem checked3 : input3.check 15 strip374Cell3 strip374Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip374Box1.domain 15)
  | 2 => some ⟨strip374Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip374Cell3, input3.certify checked3⟩
  | _ => none

theorem covers1 : strip374Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip374
