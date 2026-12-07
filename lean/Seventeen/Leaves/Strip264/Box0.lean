module

public import Seventeen.CountPlacement.Strip264

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip264

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨5, (11/35), (53/168), (-1/2), (-4786543979/10000000000), (3832057611/2000000000), (-181250000000000000000000/402366049129340115327123), 3⟩],
   [⟨5, (11/35), (53/168), 0, (2119219/625000000), (3832057611/2000000000), (-76250000000000000000000/402366049129340115327123), 2⟩],
   (-7764045514977125882688301247437412409246274695902697/12698601723475013048000000000000000000000000000000000)⟩

theorem checked0 : input0.check 17 strip264Cell0 strip264Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨5, (5350879539790197/17000000000000000), (53/168), 0, (116576667/10000000000), (3832057611/2000000000), (-76250000000000000000000/402366049129340115327123), 2⟩],
   [⟨5, (5350879539790197/17000000000000000), (53/168), (1/4), (52711691/200000000), (3832057611/2000000000), (-1250000000000000000000/21177160480491585017217), 2⟩],
   (-9822338840645427842706389918829320989791055816345759/15128869520775939403025094239448148724187319001150000)⟩

theorem checked1 : input1.check 17 strip264Cell1 strip264Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip264Box0.domain 17)
  | 0 => some ⟨strip264Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip264Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip264Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip264
