module

public import Seventeen.CountPlacement.Strip232

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip232

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input9 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨5, (29/105), (233/840), (-1/2), (-4555340197/10000000000), (18459395749/10000000000), (-9050000000000000000000/77529462132336689220669), 2⟩],
   [⟨5, (29/105), (233/840), 0, (27263533/400000000), (18459395749/10000000000), (14937500000000000000000/96911827687090670631027), 2⟩],
   (6702360000/9854352337)⟩

theorem checked9 : input9.check 17 strip232Cell9 strip232Box2.domain := by decide +kernel

def input10 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨5, (29/105), (233/840), 0, (27263533/400000000), (18459395749/10000000000), (14937500000000000000000/96911827687090670631027), 2⟩],
   [⟨5, (29/105), (233/840), (1/2), (2849002773/5000000000), (18459395749/10000000000), (41187500000000000000000/96911827687090670631027), 3⟩],
   (58342152402622375749/39417409348000000000)⟩

theorem checked10 : input10.check 17 strip232Cell10 strip232Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip232Box2.domain 17)
  | 9 => some ⟨strip232Cell9, input9.certify checked9⟩
  | 10 => some ⟨strip232Cell10, input10.certify checked10⟩
  | _ => none

theorem covers2 : strip232Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip232
