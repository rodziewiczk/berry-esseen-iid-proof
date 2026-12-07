module

public import Eighteen.CountPlacement.Strip285

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip285

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(9/8),
   [0],
   [⟨5, (19/56), (143/420), (1/4), (589442939/2000000000), (20104573549/10000000000), (-20500000000000000000000/46910671606537317229119), 3⟩],
   [⟨5, (19/56), (143/420), (1/2), (2785479153/5000000000), (20104573549/10000000000), (-44000000000000000000000/140732014819611951687357), 3⟩],
   (-378306463583066449706561210475524883/375578679699699545703125000000000000)⟩

theorem checked0 : input0.check 18 strip285Cell0 strip285Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨6, (19/56), (143/420), (-1/2), (-4996027113/10000000000), (20104573549/10000000000), (-44000000000000000000000/140732014819611951687357), 3⟩],
   [⟨6, (19/56), (571/1680), 0, 0, (1256003401/625000000), (-55000000000000000000/937815872571879920199), 2⟩, ⟨6, (571/1680), (143/420), 0, 0, (20104573549/10000000000), (-1000000000000000000000/15636890535512439076373), 2⟩],
   (-175037750825000000/961481420031230837)⟩

theorem checked1 : input1.check 18 strip285Cell1 strip285Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨6, (19/56), (571/1680), 0, 0, (1256003401/625000000), (-55000000000000000000/937815872571879920199), 2⟩, ⟨6, (571/1680), (143/420), 0, 0, (20104573549/10000000000), (-1000000000000000000000/15636890535512439076373), 2⟩],
   [⟨6, (19/56), (143/420), (1/4), (1248878819/5000000000), (20104573549/10000000000), (10625000000000000000/175915018561679509189), 2⟩],
   (55853000000/208029525163)⟩

theorem checked2 : input2.check 18 strip285Cell2 strip285Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(57/64),
   [0],
   [⟨6, (19/56), (143/420), (1/4), (1248878819/5000000000), (20104573549/10000000000), (10625000000000000000/175915018561679509189), 2⟩],
   [⟨6, (19/56), (143/420), (1/2), (2504208617/5000000000), (20104573549/10000000000), (32500000000000000000/175915018561679509189), 2⟩],
   (153595750000/208029525163)⟩

theorem checked3 : input3.check 18 strip285Cell3 strip285Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(23/32),
   [(3/2)],
   [⟨7, (19/56), (143/420), (-1/2), (-1077653439/2500000000), (20104573549/10000000000), (32500000000000000000/175915018561679509189), 2⟩],
   [⟨7, (19/56), (143/420), 0, (1153664343/10000000000), (20104573549/10000000000), (76250000000000000000/175915018561679509189), 3⟩],
   (27721240205697594171/26003690645375000000)⟩

theorem checked4 : input4.check 18 strip285Cell4 strip285Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip285Box0.domain 18)
  | 0 => some ⟨strip285Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip285Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip285Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip285Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip285Cell4, input4.certify checked4⟩
  | _ => none

theorem covers0 : strip285Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip285
