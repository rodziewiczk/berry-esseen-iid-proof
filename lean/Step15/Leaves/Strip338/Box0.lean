module

public import Step15.CountPlacement.Strip338

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip338

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(73/64),
   [],
   [⟨5, (169/420), (1512496795353131/3750000000000000), 0, (3395537/100000000), (18999554877/10000000000), (-5249935907062620000000/9499777436694824723309), 3⟩],
   [⟨5, (169/420), (1512496795353131/3750000000000000), (1/2), (5546969013/10000000000), (18999554877/10000000000), (-2749935907062620000000/9499777436694824723309), 2⟩],
   (-4274931715482693823547765353338782309625000000/5014368991238475770156700298398623578292177021)⟩

theorem checked0 : input0.check 15 strip338Cell0 strip338Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨6, (169/420), (113/280), (-1/2), (-1273495517/2500000000), (19001376159/10000000000), (-38750000000000000000000/133009633087990073288923), 2⟩],
   [⟨6, (169/420), (677/1680), 0, 0, (18996830541/10000000000), (-1562500000000000000000/66488906888054911815373), 2⟩, ⟨6, (677/1680), (113/280), 0, 0, (19001376159/10000000000), (-3750000000000000000000/133009633087990073288923), 2⟩],
   (-4565045519605173877608686285826317923686705405931/7694622832609588281250000000000000000000000000000)⟩

theorem checked1 : input1.check 15 strip338Cell1 strip338Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip338Box0.domain 15)
  | 0 => some ⟨strip338Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip338Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip338Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip338
