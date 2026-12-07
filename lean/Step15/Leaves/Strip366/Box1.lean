module

public import Step15.CountPlacement.Strip366

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip366

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(25/32),
   [1],
   [⟨7, (61/140), (367/840), (-1/2), (-1232267431/2500000000), (1921011417/1000000000), (-75000000000000000000/2689415983468845139747), 2⟩],
   [⟨7, (61/140), (367/840), 0, (9162989/312500000), (1921011417/1000000000), (976562500000000000000/4202212475018370644433), 3⟩],
   (25553267644132809/43209796642000000)⟩

theorem checked2 : input2.check 15 strip366Cell2 strip366Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip366Box1.domain 15)
  | 2 => some ⟨strip366Cell2, input2.certify checked2⟩
  | _ => none

theorem covers1 : strip366Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip366
