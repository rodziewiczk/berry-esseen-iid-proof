module

public import Eighteen.CountPlacement.Strip238

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip238

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input10 : CountLeafInput :=
  ⟨(7/8),
   [(-1/4), (11259/8192)],
   [⟨5, (17/60), (239/840), 0, (724851/31250000), (9571128727/5000000000), (-170000000000000000000/2679916042977306613011), 2⟩],
   [⟨5, (17/60), (239/840), (1/2), (1053828103/2000000000), (9571128727/5000000000), (331250000000000000000/1674947527232442482173), 2⟩],
   (36360000000/41696319679)⟩

theorem checked10 : input10.check 18 strip238Cell10 strip238Box2.domain := by decide +kernel

def input11 : CountLeafInput :=
  ⟨(11/16),
   [1],
   [⟨6, (17/60), (239/840), (-1/2), (-481086961/1250000000), (9571128727/5000000000), (331250000000000000000/1674947527232442482173), 2⟩],
   [⟨6, (17/60), (239/840), 0, (345675381/2000000000), (9571128727/5000000000), (768750000000000000000/1674947527232442482173), 3⟩],
   (79634383575009021/59566170970000000)⟩

theorem checked11 : input11.check 18 strip238Cell11 strip238Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip238Box2.domain 18)
  | 10 => some ⟨strip238Cell10, input10.certify checked10⟩
  | 11 => some ⟨strip238Cell11, input11.certify checked11⟩
  | _ => none

theorem covers2 : strip238Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip238
