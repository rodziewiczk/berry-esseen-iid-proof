module

public import Step15.CountPlacement.Strip246

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip246

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input59 : CountLeafInput :=
  ⟨(45/64),
   [1],
   [⟨5, (41/140), (247/840), (-1/2), (-4271192727/10000000000), (17645833083/10000000000), (195312500000000000000/3860025987165803390313), 2⟩],
   [⟨5, (41/140), (247/840), (-1/4), (-1499520451/10000000000), (17645833083/10000000000), (742187500000000000000/3860025987165803390313), 2⟩],
   (1396325000000/1847143097019)⟩

theorem checked59 : input59.check 15 strip246Cell59 strip246Box7.domain := by decide +kernel

def input60 : CountLeafInput :=
  ⟨(45/64),
   [2],
   [⟨5, (41/140), (247/840), (-1/4), (-1499520451/10000000000), (17645833083/10000000000), (742187500000000000000/3860025987165803390313), 2⟩],
   [⟨5, (41/140), (247/840), 0, (1193683821/10000000000), (17645833083/10000000000), (429687500000000000000/1286675329055267796771), 3⟩],
   (2373752500000/1847143097019)⟩

theorem checked60 : input60.check 15 strip246Cell60 strip246Box7.domain := by decide +kernel

def input61 : CountLeafInput :=
  ⟨(45/64),
   [],
   [⟨5, (41/140), (247/840), 0, (1193683821/10000000000), (17645833083/10000000000), (429687500000000000000/1286675329055267796771), 3⟩],
   [⟨5, (41/140), (247/840), (1/2), (1538740089/2500000000), (17645833083/10000000000), (2382812500000000000000/3860025987165803390313), 4⟩],
   (96510792854216918513/61571436567300000000)⟩

theorem checked61 : input61.check 15 strip246Cell61 strip246Box7.domain := by decide +kernel

def lookup7 : ℕ → Option (CertifiedRectangle strip246Box7.domain 15)
  | 59 => some ⟨strip246Cell59, input59.certify checked59⟩
  | 60 => some ⟨strip246Cell60, input60.certify checked60⟩
  | 61 => some ⟨strip246Cell61, input61.certify checked61⟩
  | _ => none

theorem covers7 : strip246Box7.checkLeaves lookup7 := by decide +kernel

end Sharp.Step15.Leaves.Strip246
