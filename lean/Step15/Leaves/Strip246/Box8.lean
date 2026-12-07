module

public import Step15.CountPlacement.Strip246

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip246

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input62 : CountLeafInput :=
  ⟨(45/64),
   [1],
   [⟨5, (41/140), (247/840), (-1/2), (-4271192727/10000000000), (17645833083/10000000000), (195312500000000000000/3860025987165803390313), 2⟩],
   [⟨5, (41/140), (247/840), (-1/4), (-1499520451/10000000000), (17645833083/10000000000), (742187500000000000000/3860025987165803390313), 2⟩],
   (1396325000000/1847143097019)⟩

theorem checked62 : input62.check 15 strip246Cell62 strip246Box8.domain := by decide +kernel

def input63 : CountLeafInput :=
  ⟨(45/64),
   [2],
   [⟨5, (41/140), (247/840), (-1/4), (-1499520451/10000000000), (17645833083/10000000000), (742187500000000000000/3860025987165803390313), 2⟩],
   [⟨5, (41/140), (247/840), 0, (1193683821/10000000000), (17645833083/10000000000), (429687500000000000000/1286675329055267796771), 3⟩],
   (2373752500000/1847143097019)⟩

theorem checked63 : input63.check 15 strip246Cell63 strip246Box8.domain := by decide +kernel

def input64 : CountLeafInput :=
  ⟨(45/64),
   [],
   [⟨5, (41/140), (247/840), 0, (1193683821/10000000000), (17645833083/10000000000), (429687500000000000000/1286675329055267796771), 3⟩],
   [⟨5, (41/140), (247/840), (1/2), (1538740089/2500000000), (17645833083/10000000000), (2382812500000000000000/3860025987165803390313), 4⟩],
   (287507461279797018659/184714309701900000000)⟩

theorem checked64 : input64.check 15 strip246Cell64 strip246Box8.domain := by decide +kernel

def lookup8 : ℕ → Option (CertifiedRectangle strip246Box8.domain 15)
  | 62 => some ⟨strip246Cell62, input62.certify checked62⟩
  | 63 => some ⟨strip246Cell63, input63.certify checked63⟩
  | 64 => some ⟨strip246Cell64, input64.certify checked64⟩
  | _ => none

theorem covers8 : strip246Box8.checkLeaves lookup8 := by decide +kernel

end Sharp.Step15.Leaves.Strip246
