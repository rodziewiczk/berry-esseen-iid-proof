module

public import Step15.CountPlacement.Strip243

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip243

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(29/32),
   [(5/4)],
   [⟨4, (81/280), (61/210), (-1/2), (-4598093563/10000000000), (17582652243/10000000000), (-60000000000000000000000/123078565675149205158863), 3⟩],
   [⟨4, (81/280), (61/210), (-1/4), (-566694877/2500000000), (17582652243/10000000000), (-2500000000000000000000/7239915627949953244639), 2⟩],
   (-176266139145319627758453602080809/172699050795588584960937500000000)⟩

theorem checked0 : input0.check 15 strip243Cell0 strip243Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨4, (81/280), (61/210), (-1/4), (-566694877/2500000000), (17582652243/10000000000), (-2500000000000000000000/7239915627949953244639), 2⟩],
   [⟨4, (81/280), (61/210), 0, (90642811/5000000000), (17582652243/10000000000), (-25000000000000000000000/123078565675149205158863), 2⟩],
   (-1070046784843802219346361/1629792718983315864576000)⟩

theorem checked1 : input1.check 15 strip243Cell1 strip243Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip243Box0.domain 15)
  | 0 => some ⟨strip243Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip243Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip243Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip243
