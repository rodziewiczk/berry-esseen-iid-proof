module

public import Step15.CountPlacement.Strip376

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip376

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(53/64),
   [(3/2)],
   [⟨7, (47/105), (377/840), (-1/2), (-5026821107/10000000000), (1926315921/1000000000), (-203125000000000000000/1685526430520749955971), 2⟩],
   [⟨7, (47/105), (377/840), 0, (114625007/10000000000), (1926315921/1000000000), (195312500000000000000/1404605359050059333181), 2⟩],
   (149606250000/322738062677)⟩

theorem checked2 : input2.check 15 strip376Cell2 strip376Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨7, (47/105), (377/840), 0, (114625007/10000000000), (1926315921/1000000000), (195312500000000000000/1404605359050059333181), 2⟩],
   [⟨7, (47/105), (377/840), (1/2), (5068357621/10000000000), (1926315921/1000000000), (1679687500000000000000/4213816077150177999543), 3⟩],
   (28212006534448972809/51638090028320000000)⟩

theorem checked3 : input3.check 15 strip376Cell3 strip376Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip376Box1.domain 15)
  | 2 => some ⟨strip376Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip376Cell3, input3.certify checked3⟩
  | _ => none

theorem covers1 : strip376Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip376
