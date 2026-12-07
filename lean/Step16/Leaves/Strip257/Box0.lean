module

public import Step16.CountPlacement.Strip257

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip257

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(17/16),
   [],
   [⟨4, (257/840), (38276869566063/125000000000000), 0, (571976747/10000000000), (4609201199/2500000000), (-7026869566063/14403753743750), 3⟩],
   [⟨4, (257/840), (38276869566063/125000000000000), (1/8), (1796487777/10000000000), (4609201199/2500000000), (-6050307066063/14403753743750), 3⟩],
   (-1434734800752225282688490458003911826000000/1081621038402780904547473010250225673432791)⟩

theorem checked0 : input0.check 16 strip257Cell0 strip257Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(69/64),
   [],
   [⟨4, (257/840), (43/140), (1/8), (821149537/5000000000), (2306545699/1250000000), (-13812500000/32291639779), 3⟩],
   [⟨4, (257/840), (43/140), (3/16), (1132813487/5000000000), (2306545699/1250000000), (-12718750000/32291639779), 3⟩],
   (-9228205368362265091048149986063800717/7589591790266095608603515625000000000)⟩

theorem checked1 : input1.check 16 strip257Cell1 strip257Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(53/64),
   [(5/4)],
   [⟨5, (257/840), (43/140), (-13/16), (-3929263517/5000000000), (2306545699/1250000000), (-12718750000/32291639779), 3⟩],
   [⟨5, (257/840), (43/140), (-3/4), (-907680619/1250000000), (2306545699/1250000000), (-11625000000/32291639779), 3⟩],
   (-6094172974285156250/5434784610652085247)⟩

theorem checked2 : input2.check 16 strip257Cell2 strip257Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(53/64),
   [1],
   [⟨5, (257/840), (43/140), (-3/4), (-907680619/1250000000), (2306545699/1250000000), (-11625000000/32291639779), 3⟩],
   [⟨5, (257/840), (43/140), (-1/2), (-961219527/2000000000), (2306545699/1250000000), (-7250000000/32291639779), 2⟩],
   (-541219347085375000000/777174199323248190321)⟩

theorem checked3 : input3.check 16 strip257Cell3 strip257Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨5, (257/840), (43/140), (-1/2), (-961219527/2000000000), (2306545699/1250000000), (-7250000000/32291639779), 2⟩],
   [⟨5, (257/840), (43/140), 0, (143273801/5000000000), (2306545699/1250000000), (3000000000000000000000/64583279572016145819893), 2⟩],
   (-51015164027307394044011/78502444376085675790000)⟩

theorem checked4 : input4.check 16 strip257Cell4 strip257Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip257Box0.domain 16)
  | 0 => some ⟨strip257Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip257Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip257Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip257Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip257Cell4, input4.certify checked4⟩
  | _ => none

theorem covers0 : strip257Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip257
