module

public import Step15.CountPlacement.Strip344

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip344

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨6, (43/105), (459/1120), 0, 0, (9523677571/5000000000), (-18750000000000000000/242420883611415548221), 2⟩, ⟨6, (459/1120), (689/1680), 0, 0, (19049465127/10000000000), (-2125000000000000000000/26669251172002645883901), 2⟩, ⟨6, (689/1680), (197/480), 0, 0, (595361497/312500000), (-19531250000000000000/238144598763401320897), 2⟩, ⟨6, (197/480), (23/56), 0, 0, (4763415869/2500000000), (-5625000000000000000000/66687822150821099473273), 2⟩],
   [⟨6, (43/105), (23/56), (1/2), (2463906159/5000000000), (4763415869/2500000000), (7812500000000000000/43873567213416947307), 2⟩],
   (981791015625/1638743309059)⟩

theorem checked2 : input2.check 15 strip344Cell2 strip344Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(45/64),
   [1],
   [⟨7, (43/105), (23/56), (-1/2), (-27960747/62500000), (4763415869/2500000000), (7812500000000000000/43873567213416947307), 2⟩],
   [⟨7, (43/105), (23/56), 0, (940899347/10000000000), (4763415869/2500000000), (367187500000000000000/833597777054921998833), 3⟩],
   (363011202414108243891/524397858898880000000)⟩

theorem checked3 : input3.check 15 strip344Cell3 strip344Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip344Box1.domain 15)
  | 2 => some ⟨strip344Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip344Cell3, input3.certify checked3⟩
  | _ => none

theorem covers1 : strip344Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip344
