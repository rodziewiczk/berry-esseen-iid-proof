module

public import Step15.CountPlacement.Strip323

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip323

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input3 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨6, (323/840), (27/70), (-1/2), (-5020161511/10000000000), (18852272099/10000000000), (-5000000000000000000000/32991476165294942923019), 2⟩],
   [⟨6, (323/840), (27/70), 0, (15494601/1250000000), (18852272099/10000000000), (6250000000000000000/54985793620135303569), 2⟩],
   (46677150000000/116054576737649)⟩

theorem checked3 : input3.check 15 strip323Cell3 strip323Box2.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨6, (323/840), (27/70), 0, (15494601/1250000000), (18852272099/10000000000), (6250000000000000000/54985793620135303569), 2⟩],
   [⟨6, (323/840), (27/70), (1/2), (2555364229/5000000000), (18852272099/10000000000), (62500000000000000000/164957380860405910707), 3⟩],
   (5812778121038840637/7253411046103062500)⟩

theorem checked4 : input4.check 15 strip323Cell4 strip323Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip323Box2.domain 15)
  | 3 => some ⟨strip323Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip323Cell4, input4.certify checked4⟩
  | _ => none

theorem covers2 : strip323Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip323
