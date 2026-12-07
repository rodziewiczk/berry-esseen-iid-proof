module

public import Step16.CountPlacement.Strip250

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip250

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input16 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨5, (25/84), (251/840), (-1/2), (-2354495783/5000000000), (9154723203/5000000000), (-14750000000/96124593621), 2⟩],
   [⟨5, (25/84), (251/840), 0, (477302873/10000000000), (9154723203/5000000000), (23000000000000000000000/192249187284048062296821), 2⟩],
   (4787400000/9634090117)⟩

theorem checked16 : input16.check 16 strip250Cell16 strip250Box2.domain := by decide +kernel

def input17 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨5, (25/84), (251/840), 0, (477302873/10000000000), (9154723203/5000000000), (23000000000000000000000/192249187284048062296821), 2⟩],
   [⟨5, (25/84), (251/840), (1/4), (3028425453/10000000000), (9154723203/5000000000), (49250000000000000000000/192249187284048062296821), 3⟩],
   (9814170000/9634090117)⟩

theorem checked17 : input17.check 16 strip250Cell17 strip250Box2.domain := by decide +kernel

def input18 : CountLeafInput :=
  ⟨(51/64),
   [0],
   [⟨5, (25/84), (251/840), (1/4), (3028425453/10000000000), (9154723203/5000000000), (49250000000000000000000/192249187284048062296821), 3⟩],
   [⟨5, (25/84), (251/840), (1/2), (1372997231/2500000000), (9154723203/5000000000), (75500000000000000000000/192249187284048062296821), 3⟩],
   (2676380043948658047/1881658225976562500)⟩

theorem checked18 : input18.check 16 strip250Cell18 strip250Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip250Box2.domain 16)
  | 16 => some ⟨strip250Cell16, input16.certify checked16⟩
  | 17 => some ⟨strip250Cell17, input17.certify checked17⟩
  | 18 => some ⟨strip250Cell18, input18.certify checked18⟩
  | _ => none

theorem covers2 : strip250Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip250
