module

public import Step16.CountPlacement.Strip255

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip255

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input11 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨5, (17/56), (32/105), 0, (336011377/10000000000), (4603065133/2500000000), (26000000000000000000000/386657471172096664367793), 2⟩],
   [⟨5, (17/56), (32/105), (1/4), (2882226329/10000000000), (4603065133/2500000000), (78500000000000000000000/386657471172096664367793), 2⟩],
   (2457532000000/3048472386921)⟩

theorem checked11 : input11.check 16 strip255Cell11 strip255Box2.domain := by decide +kernel

def input12 : CountLeafInput :=
  ⟨(13/16),
   [0],
   [⟨5, (17/56), (32/105), (1/4), (2882226329/10000000000), (4603065133/2500000000), (78500000000000000000000/386657471172096664367793), 2⟩],
   [⟨5, (17/56), (32/105), (1/2), (5359315369/10000000000), (4603065133/2500000000), (131000000000000000000000/386657471172096664367793), 3⟩],
   (10450875583608156781/7938730174273437500)⟩

theorem checked12 : input12.check 16 strip255Cell12 strip255Box2.domain := by decide +kernel

def input13 : CountLeafInput :=
  ⟨(41/64),
   [1],
   [⟨6, (607308306112667/2000000000000000), (32/105), (-1/2), (-3275313599/10000000000), (4603065133/2500000000), (131000000000000000000000/386657471172096664367793), 3⟩],
   [⟨6, (607308306112667/2000000000000000), (32/105), 0, (1224215147/5000000000), (4603065133/2500000000), (236000000000000000000000/386657471172096664367793), 4⟩],
   (121876100100386668000000000000000000000/92601287178404720752837874524380014331)⟩

theorem checked13 : input13.check 16 strip255Cell13 strip255Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip255Box2.domain 16)
  | 11 => some ⟨strip255Cell11, input11.certify checked11⟩
  | 12 => some ⟨strip255Cell12, input12.certify checked12⟩
  | 13 => some ⟨strip255Cell13, input13.certify checked13⟩
  | _ => none

theorem covers2 : strip255Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip255
