module

public import Step15.CountPlacement.Strip308

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip308

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input6 : CountLeafInput :=
  ⟨(3/4),
   [(3/2)],
   [⟨6, (11/30), (103/280), (-1/2), (-4797140629/10000000000), (9338193053/5000000000), (-312500000000000000000/32683675678322224434011), 2⟩],
   [⟨6, (11/30), (103/280), 0, (125268893/2500000000), (9338193053/5000000000), (117187500000000000000/453939940070949780259), 3⟩],
   (35870748653554931817/40286372659280000000)⟩

theorem checked6 : input6.check 15 strip308Cell6 strip308Box2.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(3/4),
   [],
   [⟨6, (5500483927900253/15000000000000000), (103/280), 0, (126412227/2500000000), (9338193053/5000000000), (117187500000000000000/453939940070949780259), 3⟩],
   [⟨6, (5500483927900253/15000000000000000), (103/280), (1/2), (1360209961/2500000000), (9338193053/5000000000), (2148437500000000000000/4085459460638548022331), 4⟩],
   (498204842410485164125000000000000000000/559564043706022421963564866746073787333)⟩

theorem checked7 : input7.check 15 strip308Cell7 strip308Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip308Box2.domain 15)
  | 6 => some ⟨strip308Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip308Cell7, input7.certify checked7⟩
  | _ => none

theorem covers2 : strip308Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip308
