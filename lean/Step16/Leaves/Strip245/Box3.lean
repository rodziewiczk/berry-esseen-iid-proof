module

public import Step16.CountPlacement.Strip245

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip245

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input21 : CountLeafInput :=
  ⟨(49/64),
   [],
   [⟨5, (7/24), (41/140), (-1/2), (-922175033/2000000000), (9101468821/5000000000), (-325000000/3185514087), 2⟩],
   [⟨5, (7/24), (41/140), 0, (64536631/1000000000), (9101468821/5000000000), (22000000000000000000000/127420563508031855140877), 2⟩],
   (191496000000/270445154483)⟩

theorem checked21 : input21.check 16 strip245Cell21 strip245Box3.domain := by decide +kernel

def input22 : CountLeafInput :=
  ⟨(49/64),
   [],
   [⟨5, (7/24), (41/140), 0, (64536631/1000000000), (9101468821/5000000000), (22000000000000000000000/127420563508031855140877), 2⟩],
   [⟨5, (7/24), (41/140), (1/4), (1600799537/5000000000), (9101468821/5000000000), (39500000000000000000000/127420563508031855140877), 3⟩],
   (47874000000/38635022069)⟩

theorem checked22 : input22.check 16 strip245Cell22 strip245Box3.domain := by decide +kernel

def input23 : CountLeafInput :=
  ⟨(49/64),
   [0],
   [⟨5, (7/24), (41/140), (1/4), (1600799537/5000000000), (9101468821/5000000000), (39500000000000000000000/127420563508031855140877), 3⟩],
   [⟨5, (7/24), (41/140), (1/2), (5651447941/10000000000), (9101468821/5000000000), (57000000000000000000000/127420563508031855140877), 3⟩],
   (785206940918968863/528213192349609375)⟩

theorem checked23 : input23.check 16 strip245Cell23 strip245Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip245Box3.domain 16)
  | 21 => some ⟨strip245Cell21, input21.certify checked21⟩
  | 22 => some ⟨strip245Cell22, input22.certify checked22⟩
  | 23 => some ⟨strip245Cell23, input23.certify checked23⟩
  | _ => none

theorem covers3 : strip245Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step16.Leaves.Strip245
