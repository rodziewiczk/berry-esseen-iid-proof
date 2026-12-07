module

public import Step15.CountPlacement.Strip361

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip361

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input3 : CountLeafInput :=
  ⟨(49/64),
   [1],
   [⟨7, (361/840), (181/420), (-1/2), (-4856579299/10000000000), (19179380581/10000000000), (19531250000000000000/1048872375512483748219), 2⟩],
   [⟨7, (361/840), (181/420), 0, (101935897/2500000000), (19179380581/10000000000), (97656250000000000000/349624125170827916073), 3⟩],
   (262614023084160842787/428010862544498000000)⟩

theorem checked3 : input3.check 15 strip361Cell3 strip361Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip361Box1.domain 15)
  | 3 => some ⟨strip361Cell3, input3.certify checked3⟩
  | _ => none

theorem covers1 : strip361Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip361
