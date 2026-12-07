module

public import Seventeen.CountPlacement.Strip232

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip232

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input5 : CountLeafInput :=
  ⟨(25/32),
   [(5/4)],
   [⟨5, (29/105), (233/840), (-3/4), (-356832263/500000000), (18459395749/10000000000), (-19550000000000000000000/77529462132336689220669), 2⟩],
   [⟨5, (29/105), (233/840), (-5/8), (-731756207/1250000000), (18459395749/10000000000), (-1300000000000000000000/7048132921121517201879), 2⟩],
   (-13253073800361891674899632385253510944773/20811847386270727283737600000000000000000)⟩

theorem checked5 : input5.check 17 strip232Cell5 strip232Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(25/32),
   [1],
   [⟨5, (29/105), (233/840), (-5/8), (-731756207/1250000000), (18459395749/10000000000), (-1300000000000000000000/7048132921121517201879), 2⟩],
   [⟨5, (29/105), (233/840), (-1/2), (-4555340197/10000000000), (18459395749/10000000000), (-9050000000000000000000/77529462132336689220669), 2⟩],
   (-316257112772015625000/812962788526200284521)⟩

theorem checked6 : input6.check 17 strip232Cell6 strip232Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(25/32),
   [1],
   [⟨5, (29/105), (233/840), (-1/2), (-4555340197/10000000000), (18459395749/10000000000), (-9050000000000000000000/77529462132336689220669), 2⟩],
   [⟨5, (29/105), (233/840), (-1/4), (-483241587/2500000000), (18459395749/10000000000), (1812500000000000000000/96911827687090670631027), 2⟩],
   (2408660625/19708704674)⟩

theorem checked7 : input7.check 17 strip232Cell7 strip232Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨5, (29/105), (233/840), (-1/4), (-483241587/2500000000), (18459395749/10000000000), (1812500000000000000000/96911827687090670631027), 2⟩],
   [⟨5, (29/105), (233/840), 0, (27263533/400000000), (18459395749/10000000000), (14937500000000000000000/96911827687090670631027), 2⟩],
   (19022947249989597327/54368840480000000000)⟩

theorem checked8 : input8.check 17 strip232Cell8 strip232Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip232Box1.domain 17)
  | 5 => some ⟨strip232Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip232Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip232Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip232Cell8, input8.certify checked8⟩
  | _ => none

theorem covers1 : strip232Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip232
