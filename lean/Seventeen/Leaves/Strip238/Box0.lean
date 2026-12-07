module

public import Seventeen.CountPlacement.Strip238

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip238

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨4, (17/60), (239/840), 0, (435669083/10000000000), (3720586079/2000000000), (-185000000000000000000/411222671811141907101), 3⟩],
   [⟨4, (17/60), (239/840), (1/8), (66147117/400000000), (3720586079/2000000000), (-2990000000000000000000/7813230764411696234919), 3⟩],
   (-15334969069623035346246771251814400597/12046680155310167040300000000000000000)⟩

theorem checked0 : input0.check 17 strip238Cell0 strip238Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨4, (17/60), (239/840), (1/8), (66147117/400000000), (3720586079/2000000000), (-2990000000000000000000/7813230764411696234919), 3⟩],
   [⟨4, (17/60), (239/840), (3/16), (1137437713/5000000000), (3720586079/2000000000), (-2727500000000000000000/7813230764411696234919), 3⟩],
   (-141619706444375000000/120466801553101670403)⟩

theorem checked1 : input1.check 17 strip238Cell1 strip238Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(51/64),
   [1],
   [⟨5, (17/60), (239/840), (-13/16), (-3893442949/5000000000), (3720586079/2000000000), (-2727500000000000000000/7813230764411696234919), 3⟩],
   [⟨5, (17/60), (239/840), (-3/4), (-3587712341/5000000000), (3720586079/2000000000), (-2465000000000000000000/7813230764411696234919), 2⟩],
   (-691165627812500000/644207494936372569)⟩

theorem checked2 : input2.check 17 strip238Cell2 strip238Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(51/64),
   [1],
   [⟨5, (17/60), (239/840), (-3/4), (-3587712341/5000000000), (3720586079/2000000000), (-2465000000000000000000/7813230764411696234919), 2⟩],
   [⟨5, (17/60), (239/840), (-1/2), (-2335437613/5000000000), (3720586079/2000000000), (-1415000000000000000000/7813230764411696234919), 2⟩],
   (-8351312992614831872591/12597835456533508016000)⟩

theorem checked3 : input3.check 17 strip238Cell3 strip238Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip238Box0.domain 17)
  | 0 => some ⟨strip238Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip238Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip238Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip238Cell3, input3.certify checked3⟩
  | _ => none

theorem covers0 : strip238Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip238
