module

public import Step15.CountPlacement.Strip243

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip243

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨4, (81/280), (61/210), (-1/2), (-4598093563/10000000000), (17582652243/10000000000), (-60000000000000000000000/123078565675149205158863), 3⟩],
   [⟨4, (81/280), (61/210), 0, (90642811/5000000000), (17582652243/10000000000), (-25000000000000000000000/123078565675149205158863), 2⟩],
   (-717720753189009479956936248640351860973959315993397/1113451677133714478225000000000000000000000000000000)⟩

theorem checked2 : input2.check 15 strip243Cell2 strip243Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip243Box1.domain 15)
  | 2 => some ⟨strip243Cell2, input2.certify checked2⟩
  | _ => none

theorem covers1 : strip243Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip243
