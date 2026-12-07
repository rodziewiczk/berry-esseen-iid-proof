module

public import Step15.CountPlacement.Strip284

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip284

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input23 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨5, (71/210), (19/56), 0, (19370867/5000000000), (9168647359/5000000000), (-390625000000000000000/8022566437168624935629), 2⟩],
   [⟨5, (71/210), (19/56), (1/2), (4964326/9765625), (9168647359/5000000000), (898437500000000000000/4011283219432563283671), 3⟩],
   (18850387500000/23343202259239)⟩

theorem checked23 : input23.check 15 strip284Cell23 strip284Box2.domain := by decide +kernel

def input24 : CountLeafInput :=
  ⟨(43/64),
   [1],
   [⟨6, (71/210), (19/56), (-1/2), (-4028712911/10000000000), (9168647359/5000000000), (898437500000000000000/4011283219432563283671), 3⟩],
   [⟨6, (71/210), (19/56), 0, (770277181/5000000000), (9168647359/5000000000), (664062500000000000000/1337094406477521094557), 4⟩],
   (100761646873519317609/93372809036956000000)⟩

theorem checked24 : input24.check 15 strip284Cell24 strip284Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip284Box2.domain 15)
  | 23 => some ⟨strip284Cell23, input23.certify checked23⟩
  | 24 => some ⟨strip284Cell24, input24.certify checked24⟩
  | _ => none

theorem covers2 : strip284Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip284
