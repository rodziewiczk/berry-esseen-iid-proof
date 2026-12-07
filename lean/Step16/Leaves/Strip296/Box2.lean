module

public import Step16.CountPlacement.Strip296

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip296

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input5 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨6, (37/105), (99/280), (-1/2), (-4889608123/10000000000), (9561562079/5000000000), (-2750000000/33465467273), 2⟩],
   [⟨6, (37/105), (99/280), 0, (33112009/1000000000), (9561562079/5000000000), (100000000000000000000/557757788000139439447), 2⟩],
   (663254375000/1001602523279)⟩

theorem checked5 : input5.check 16 strip296Cell5 strip296Box2.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(51/64),
   [],
   [⟨6, (37/105), (99/280), 0, (33112009/1000000000), (9561562079/5000000000), (100000000000000000000/557757788000139439447), 2⟩],
   [⟨6, (37/105), (99/280), (1/2), (1061104733/2000000000), (9561562079/5000000000), (737500000000000000000/1673273364000418318341), 3⟩],
   (4689372707784326163/5008012616395000000)⟩

theorem checked6 : input6.check 16 strip296Cell6 strip296Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip296Box2.domain 16)
  | 5 => some ⟨strip296Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip296Cell6, input6.certify checked6⟩
  | _ => none

theorem covers2 : strip296Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step16.Leaves.Strip296
