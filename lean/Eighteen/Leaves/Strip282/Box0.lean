module

public import Eighteen.CountPlacement.Strip282

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip282

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(71/64),
   [0],
   [⟨5, (47/140), (283/840), (1/4), (1437318341/5000000000), (20052927417/10000000000), (-19000000000000000000000/46790163965729508498909), 3⟩],
   [⟨5, (47/140), (283/840), (1/2), (2744678961/5000000000), (20052927417/10000000000), (-39500000000000000000000/140370491897188525496727), 2⟩],
   (-2236922483442643405116565267999579683/2476744234779004482500000000000000000)⟩

theorem checked0 : input0.check 18 strip282Cell0 strip282Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨6, (47/140), (283/840), (-1/2), (-199529227/400000000), (20052927417/10000000000), (-39500000000000000000000/140370491897188525496727), 2⟩],
   [⟨6, (47/140), (283/840), 0, (1005797/1250000000), (20052927417/10000000000), (-500000000000000000000/15596721321909836166303), 2⟩],
   (-219792045156250000/2972093081734805379)⟩

theorem checked1 : input1.check 18 strip282Cell1 strip282Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨6, (47/140), (283/840), 0, (1005797/1250000000), (20052927417/10000000000), (-500000000000000000000/15596721321909836166303), 2⟩],
   [⟨6, (47/140), (283/840), (1/4), (634981223/2500000000), (20052927417/10000000000), (63476562500000000/685402792611914531), 2⟩],
   (8098685000000/20641591259391)⟩

theorem checked2 : input2.check 18 strip282Cell2 strip282Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(7/8),
   [0],
   [⟨6, (47/140), (283/840), (1/4), (634981223/2500000000), (20052927417/10000000000), (63476562500000000/685402792611914531), 2⟩],
   [⟨6, (47/140), (283/840), (1/2), (2521387993/5000000000), (20052927417/10000000000), (148925781250000000/685402792611914531), 3⟩],
   (17872960000000/20641591259391)⟩

theorem checked3 : input3.check 18 strip282Cell3 strip282Box0.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(45/64),
   [(3/2)],
   [⟨7, (47/140), (283/840), (-1/2), (-835869799/2000000000), (20052927417/10000000000), (148925781250000000/685402792611914531), 3⟩],
   [⟨7, (47/140), (283/840), 0, (660203983/5000000000), (20052927417/10000000000), (319824218750000000/685402792611914531), 4⟩],
   (9388631049255540747/8600663024746250000)⟩

theorem checked4 : input4.check 18 strip282Cell4 strip282Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip282Box0.domain 18)
  | 0 => some ⟨strip282Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip282Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip282Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip282Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip282Cell4, input4.certify checked4⟩
  | _ => none

theorem covers0 : strip282Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip282
