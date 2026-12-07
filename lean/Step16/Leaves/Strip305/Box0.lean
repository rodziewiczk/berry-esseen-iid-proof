module

public import Step16.CountPlacement.Strip305

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip305

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(17/16),
   [],
   [⟨5, (61/168), (51/140), 0, (94868957/10000000000), (19249171729/10000000000), (-3625000000/8421512631), 3⟩],
   [⟨5, (61/168), (51/140), (1/8), (667897739/5000000000), (19249171729/10000000000), (-3078125000/8421512631), 3⟩],
   (-8598642260816389402476790037876759/8098456085174851950000000000000000)⟩

theorem checked0 : input0.check 16 strip305Cell0 strip305Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(17/16),
   [(-1/4), (5273/4096)],
   [⟨5, (61/168), (51/140), (1/8), (667897739/5000000000), (19249171729/10000000000), (-3078125000/8421512631), 3⟩],
   [⟨5, (61/168), (51/140), (3/16), (1967721589/10000000000), (19249171729/10000000000), (-2804687500/8421512631), 2⟩],
   (-9712176174662500000/9880116423913319379)⟩

theorem checked1 : input1.check 16 strip305Cell1 strip305Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(17/16),
   [(-1/8), (12455/8192)],
   [⟨5, (61/168), (51/140), (3/16), (1967721589/10000000000), (19249171729/10000000000), (-2804687500/8421512631), 2⟩],
   [⟨5, (61/168), (51/140), (1/4), (52130349/200000000), (19249171729/10000000000), (-843750000/2807170877), 3⟩],
   (-8842637206637500000/9880116423913319379)⟩

theorem checked2 : input2.check 16 strip305Cell2 strip305Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(17/16),
   [0],
   [⟨5, (61/168), (51/140), (1/4), (52130349/200000000), (19249171729/10000000000), (-843750000/2807170877), 3⟩],
   [⟨5, (61/168), (51/140), (1/2), (2609003997/5000000000), (19249171729/10000000000), (-1437500000/8421512631), 2⟩],
   (-4945022227600000000/9880116423913319379)⟩

theorem checked3 : input3.check 16 strip305Cell3 strip305Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨6, (61/168), (51/140), (-1/2), (-500750949/1000000000), (19249171729/10000000000), (-1437500000/8421512631), 2⟩],
   [⟨6, (61/168), (51/140), 0, (115053173/10000000000), (19249171729/10000000000), (12000000000000000000000/134744202124033686050531), 2⟩],
   (3519271085980654179/10719883482312500000)⟩

theorem checked4 : input4.check 16 strip305Cell4 strip305Box0.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(53/64),
   [(-1/4), (5733/4096)],
   [⟨6, (5816972327662137/16000000000000000), (51/140), 0, (5878707/312500000), (19249171729/10000000000), (12000000000000000000000/134744202124033686050531), 2⟩],
   [⟨6, (5816972327662137/16000000000000000), (51/140), (1/2), (5189638289/10000000000), (19249171729/10000000000), (47000000000000000000000/134744202124033686050531), 3⟩],
   (15577363174227294688000000000000000000000/47488630955732304442194131242508523798253)⟩

theorem checked5 : input5.check 16 strip305Cell5 strip305Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip305Box0.domain 16)
  | 0 => some ⟨strip305Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip305Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip305Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip305Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip305Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip305Cell5, input5.certify checked5⟩
  | _ => none

theorem covers0 : strip305Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip305
