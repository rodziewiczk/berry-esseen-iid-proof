module

public import Seventeen.CountPlacement.Strip262

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip262

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input15 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨5, (131/420), (263/840), 0, (45498083/10000000000), (597531737/312500000), (-13550000000000000000000/80308265435558349297801), 2⟩],
   [⟨5, (131/420), (263/840), (1/2), (40772117/80000000), (597531737/312500000), (9312500000000000000000/100385331816118588175937), 2⟩],
   (2483463750000/6263922645269)⟩

theorem checked15 : input15.check 17 strip262Cell15 strip262Box2.domain := by decide +kernel

def input16 : CountLeafInput :=
  ⟨(23/32),
   [(3/2)],
   [⟨6, (131/420), (263/840), (-1/2), (-1094568009/2500000000), (597531737/312500000), (9312500000000000000000/100385331816118588175937), 2⟩],
   [⟨6, (131/420), (263/840), 0, (528229221/5000000000), (597531737/312500000), (35562500000000000000000/100385331816118588175937), 3⟩],
   (140512934837391519123/125278452905380000000)⟩

theorem checked16 : input16.check 17 strip262Cell16 strip262Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip262Box2.domain 17)
  | 15 => some ⟨strip262Cell15, input15.certify checked15⟩
  | 16 => some ⟨strip262Cell16, input16.certify checked16⟩
  | _ => none

theorem covers2 : strip262Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip262
