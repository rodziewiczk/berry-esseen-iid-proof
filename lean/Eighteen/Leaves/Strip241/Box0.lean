module

public import Eighteen.CountPlacement.Strip241

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip241

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(57/64),
   [(5/4)],
   [⟨5, (241/840), (121/420), (-3/4), (-3523920433/5000000000), (1921388741/1000000000), (-65500000000000000000000/134497211854490030962269), 3⟩],
   [⟨5, (241/840), (121/420), (-1/2), (-4734291583/10000000000), (1921388741/1000000000), (-16000000000000000000000/44832403951496676987423), 3⟩],
   (-1686365581384151447656054769572474143/1438358667438718363790000000000000000)⟩

theorem checked0 : input0.check 18 strip241Cell0 strip241Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(57/64),
   [1],
   [⟨5, (241/840), (121/420), (-1/2), (-4734291583/10000000000), (1921388741/1000000000), (-16000000000000000000000/44832403951496676987423), 3⟩],
   [⟨5, (241/840), (121/420), (-3/8), (-141364463/400000000), (1921388741/1000000000), (-39250000000000000000000/134497211854490030962269), 2⟩],
   (-142467608699850000000/143835866743871836379)⟩

theorem checked1 : input1.check 18 strip241Cell1 strip241Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨5, (241/840), (121/420), (-3/8), (-141364463/400000000), (1921388741/1000000000), (-39250000000000000000000/134497211854490030962269), 2⟩],
   [⟨5, (241/840), (121/420), (-1/4), (-231093611/1000000000), (1921388741/1000000000), (-500000000000000000000/2204872325483443130529), 2⟩],
   (-111918389233350000000/143835866743871836379)⟩

theorem checked2 : input2.check 18 strip241Cell2 strip241Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(57/64),
   [],
   [⟨5, (241/840), (121/420), (-1/4), (-231093611/1000000000), (1921388741/1000000000), (-500000000000000000000/2204872325483443130529), 2⟩],
   [⟨5, (241/840), (121/420), 0, (1477573/80000000), (1921388741/1000000000), (-13000000000000000000000/134497211854490030962269), 2⟩],
   (-23613306463042044771650103/35958966685967959094750000)⟩

theorem checked3 : input3.check 18 strip241Cell3 strip241Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip241Box0.domain 18)
  | 0 => some ⟨strip241Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip241Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip241Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip241Cell3, input3.certify checked3⟩
  | _ => none

theorem covers0 : strip241Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip241
