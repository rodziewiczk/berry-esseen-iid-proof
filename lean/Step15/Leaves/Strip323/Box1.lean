module

public import Step15.CountPlacement.Strip323

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip323

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input1 : CountLeafInput :=
  ⟨(67/64),
   [(-1/4), (331/256)],
   [⟨5, (323/840), (27/70), 0, (19312003/5000000000), (18852272099/10000000000), (-13750000000000000000000/32991476165294942923019), 3⟩],
   [⟨5, (323/840), (27/70), (1/2), (1037065011/2000000000), (18852272099/10000000000), (-5000000000000000000000/32991476165294942923019), 2⟩],
   (-3477444302151303556504818966744303/8004940866452181839000000000000000)⟩

theorem checked1 : input1.check 15 strip323Cell1 strip323Box1.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(13/16),
   [],
   [⟨6, (323/840), (27/70), (-1/2), (-5020161511/10000000000), (18852272099/10000000000), (-5000000000000000000000/32991476165294942923019), 2⟩],
   [⟨6, (323/840), (27/70), 0, (15494601/1250000000), (18852272099/10000000000), (6250000000000000000/54985793620135303569), 2⟩],
   (6310935163143287019/18133527615257656250)⟩

theorem checked2 : input2.check 15 strip323Cell2 strip323Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip323Box1.domain 15)
  | 1 => some ⟨strip323Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip323Cell2, input2.certify checked2⟩
  | _ => none

theorem covers1 : strip323Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip323
