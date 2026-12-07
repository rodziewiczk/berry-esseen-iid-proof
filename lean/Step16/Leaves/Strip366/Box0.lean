module

public import Step16.CountPlacement.Strip366

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip366

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(71/64),
   [],
   [⟨6, (61/140), (11164626076201/25600000000000), 0, (18556253/625000000), (19836093019/10000000000), (-1564626076201/3173774882560), 3⟩],
   [⟨6, (61/140), (11164626076201/25600000000000), (1/2), (690806713/1250000000), (19836093019/10000000000), (-764626076201/3173774882560), 2⟩],
   (-55151114796387816852971416744752000000/74941771799524789979289503127251056753)⟩

theorem checked0 : input0.check 16 strip366Cell0 strip366Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨7, (61/140), (367/840), (-1/2), (-5116308053/10000000000), (9920060301/5000000000), (-515000000/2083212663), 2⟩],
   [⟨7, (61/140), (733/1680), 0, 0, (3967415467/2000000000), (2000000000000000000000/208289312028052072328007), 2⟩, ⟨7, (733/1680), (367/840), 0, 0, (9920060301/5000000000), (2000000000000000000000/416642532684104160633171), 2⟩],
   (1010000000/21604898321)⟩

theorem checked1 : input1.check 16 strip366Cell1 strip366Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨7, (61/140), (733/1680), 0, 0, (3967415467/2000000000), (2000000000000000000000/208289312028052072328007), 2⟩, ⟨7, (733/1680), (367/840), 0, 0, (9920060301/5000000000), (2000000000000000000000/416642532684104160633171), 2⟩],
   [⟨7, (61/140), (367/840), (1/2), (2469940021/5000000000), (9920060301/5000000000), (107000000000000000000000/416642532684104160633171), 3⟩],
   (216034231898373/345678373136000)⟩

theorem checked2 : input2.check 16 strip366Cell2 strip366Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip366Box0.domain 16)
  | 0 => some ⟨strip366Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip366Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip366Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip366Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip366
