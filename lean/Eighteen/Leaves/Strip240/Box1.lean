module

public import Eighteen.CountPlacement.Strip240

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip240

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input6 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨5, (2/7), (241/840), (-1/2), (-2366224949/5000000000), (95950867/50000000), (-15500000000000000000000/44777071259121216379917), 3⟩],
   [⟨5, (2/7), (241/840), 0, (99694827/5000000000), (95950867/50000000), (-11500000000000000000000/134331213777363649139751), 2⟩],
   (-21450198211415803832724904648479699/75851532219802625000000000000000000)⟩

theorem checked6 : input6.check 18 strip240Cell6 strip240Box1.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨5, (2/7), (241/840), 0, (99694827/5000000000), (95950867/50000000), (-11500000000000000000000/134331213777363649139751), 2⟩],
   [⟨5, (2/7), (241/840), (1/4), (545153731/2000000000), (95950867/50000000), (1562500000000000000/34982086928930676073), 2⟩],
   (5184375/22364057)⟩

theorem checked7 : input7.check 18 strip240Cell7 strip240Box1.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(7/8),
   [0],
   [⟨5, (2/7), (241/840), (1/4), (545153731/2000000000), (95950867/50000000), (1562500000000000000/34982086928930676073), 2⟩],
   [⟨5, (2/7), (241/840), (1/2), (5237510439/10000000000), (95950867/50000000), (18359375000000000000/104946260786792028219), 2⟩],
   (154012905854703/475831000000000)⟩

theorem checked8 : input8.check 18 strip240Cell8 strip240Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip240Box1.domain 18)
  | 6 => some ⟨strip240Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip240Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip240Cell8, input8.certify checked8⟩
  | _ => none

theorem covers1 : strip240Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip240
