module

public import Step15.CountPlacement.Strip373

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip373

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(13/16),
   [(3/2)],
   [⟨7, (373/840), (187/420), (-1/2), (-312737487/625000000), (19248420733/10000000000), (-6250000000000000000000/67369472556724582546519), 2⟩],
   [⟨7, (373/840), (187/420), 0, (161436687/10000000000), (19248420733/10000000000), (78125000000000000000/467843559515954298481), 2⟩],
   (159181050000000/288494825359357)⟩

theorem checked2 : input2.check 15 strip373Cell2 strip373Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(13/16),
   [0],
   [⟨7, (373/840), (187/420), 0, (161436687/10000000000), (19248420733/10000000000), (78125000000000000000/467843559515954298481), 2⟩],
   [⟨7, (373/840), (187/420), (1/2), (2550492571/5000000000), (19248420733/10000000000), (1796875000000000000000/4210592035643588686329), 3⟩],
   (10138310772760369941/18030926584959812500)⟩

theorem checked3 : input3.check 15 strip373Cell3 strip373Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip373Box1.domain 15)
  | 2 => some ⟨strip373Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip373Cell3, input3.certify checked3⟩
  | _ => none

theorem covers1 : strip373Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip373
