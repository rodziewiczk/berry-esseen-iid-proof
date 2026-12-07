module

public import Step15.CountPlacement.Strip338

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip338

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨6, (169/420), (113/280), (-1/2), (-1273495517/2500000000), (19001376159/10000000000), (-38750000000000000000000/133009633087990073288923), 2⟩],
   [⟨6, (169/420), (677/1680), 0, 0, (18996830541/10000000000), (-1562500000000000000000/66488906888054911815373), 2⟩, ⟨6, (677/1680), (113/280), 0, 0, (19001376159/10000000000), (-3750000000000000000000/133009633087990073288923), 2⟩],
   (-1727996218582095085739040099820234973/30212804717693419097250000000000000000)⟩

theorem checked2 : input2.check 15 strip338Cell2 strip338Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨6, (169/420), (677/1680), 0, 0, (18996830541/10000000000), (-1562500000000000000000/66488906888054911815373), 2⟩, ⟨6, (677/1680), (113/280), 0, 0, (19001376159/10000000000), (-3750000000000000000000/133009633087990073288923), 2⟩],
   [⟨6, (169/420), (113/280), (1/2), (2475714691/5000000000), (19001376159/10000000000), (244140625000000000000/1039137758711994528531), 3⟩],
   (713955294435887877429/2080134172657060000000)⟩

theorem checked3 : input3.check 15 strip338Cell3 strip338Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip338Box1.domain 15)
  | 2 => some ⟨strip338Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip338Cell3, input3.certify checked3⟩
  | _ => none

theorem covers1 : strip338Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip338
