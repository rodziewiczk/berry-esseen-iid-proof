module

public import Step15.CountPlacement.Strip249

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip249

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨4, (83/280), (25/84), (-1/2), (-569246759/1250000000), (17707708073/10000000000), (-16875000000000000000000/30988489124930914553809), 3⟩],
   [⟨4, (83/280), (25/84), 0, (156509881/10000000000), (17707708073/10000000000), (-8125000000000000000000/30988489124930914553809), 2⟩],
   (-384969212545170318494917682687378571/502444748549990978036000000000000000)⟩

theorem checked0 : input0.check 15 strip249Cell0 strip249Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨4, (83/280), (25/84), 0, (156509881/10000000000), (17707708073/10000000000), (-8125000000000000000000/30988489124930914553809), 2⟩],
   [⟨4, (83/280), (25/84), (1/16), (388273327/5000000000), (17707708073/10000000000), (-7031250000000000000000/30988489124930914553809), 2⟩],
   (-88865524394062500000/125611187137497744509)⟩

theorem checked1 : input1.check 15 strip249Cell1 strip249Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨4, (83/280), (499/1680), (1/16), (435941051/5000000000), (8848742837/5000000000), (-1718750000000000000000/7742649981792825365203), 2⟩],
   [⟨4, (83/280), (499/1680), (1/8), (1497901901/10000000000), (8848742837/5000000000), (-1445312500000000000000/7742649981792825365203), 2⟩],
   (-68921688117160925840808/102792093939923107878125)⟩

theorem checked2 : input2.check 15 strip249Cell2 strip249Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(15/16),
   [],
   [⟨4, (499/1680), (25/84), (1/16), (870708101/10000000000), (17707708073/10000000000), (-7031250000000000000000/30988489124930914553809), 2⟩],
   [⟨4, (499/1680), (25/84), (1/8), (1496534213/10000000000), (17707708073/10000000000), (-5937500000000000000000/30988489124930914553809), 2⟩],
   (-37839028327898090584150503/56590620751546566950262500)⟩

theorem checked3 : input3.check 15 strip249Cell3 strip249Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip249Box0.domain 15)
  | 0 => some ⟨strip249Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip249Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip249Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip249Cell3, input3.certify checked3⟩
  | _ => none

theorem covers0 : strip249Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip249
