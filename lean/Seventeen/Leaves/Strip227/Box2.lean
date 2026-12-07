module

public import Seventeen.CountPlacement.Strip227

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip227

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input14 : CountLeafInput :=
  ⟨(3/4),
   [],
   [⟨5, (227/840), (19/70), (-1/2), (-885387773/2000000000), (91676561/50000000), (-2000000000000000000000/32086796345208851349719), 2⟩],
   [⟨5, (227/840), (19/70), 0, (887223621/10000000000), (91676561/50000000), (900000000000000000000/4278239513657609118101), 3⟩],
   (114275238000000/123589110672101)⟩

theorem checked14 : input14.check 17 strip227Cell14 strip227Box2.domain := by decide +kernel

def input15 : CountLeafInput :=
  ⟨(3/4),
   [],
   [⟨5, (227/840), (19/70), 0, (887223621/10000000000), (91676561/50000000), (900000000000000000000/4278239513657609118101), 3⟩],
   [⟨5, (227/840), (19/70), (1/2), (23034857/39062500), (91676561/50000000), (200000000000000000000/414023178741058946913), 3⟩],
   (584981283817200759237/386215970850315625000)⟩

theorem checked15 : input15.check 17 strip227Cell15 strip227Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip227Box2.domain 17)
  | 14 => some ⟨strip227Cell14, input14.certify checked14⟩
  | 15 => some ⟨strip227Cell15, input15.certify checked15⟩
  | _ => none

theorem covers2 : strip227Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip227
