module

public import Step15.CountPlacement.Strip379

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip379

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(53/64),
   [(3/2)],
   [⟨7, (379/840), (19/42), (-1/2), (-2522340979/5000000000), (19276893927/10000000000), (-20000000000000000000000/134938257469324856008441), 2⟩],
   [⟨7, (379/840), (19/42), 0, (73373949/10000000000), (19276893927/10000000000), (15625000000000000000/140560684892156854521), 2⟩],
   (23338575000000/62101613102429)⟩

theorem checked2 : input2.check 15 strip379Cell2 strip379Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨7, (379/840), (19/42), 0, (73373949/10000000000), (19276893927/10000000000), (15625000000000000000/140560684892156854521), 2⟩],
   [⟨7, (379/840), (19/42), (1/2), (5041513703/10000000000), (19276893927/10000000000), (156250000000000000000/421682054676470563563), 3⟩],
   (82758856316766663033/155254032756072500000)⟩

theorem checked3 : input3.check 15 strip379Cell3 strip379Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip379Box1.domain 15)
  | 2 => some ⟨strip379Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip379Cell3, input3.certify checked3⟩
  | _ => none

theorem covers1 : strip379Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip379
