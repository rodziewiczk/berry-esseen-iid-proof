module

public import Step15.CountPlacement.Strip377

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip377

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(53/64),
   [(3/2)],
   [⟨7, (377/840), (9/20), (-1/2), (-100666813/200000000), (4816962217/2500000000), (-500000000000000000000/3853569773186186601459), 2⟩],
   [⟨7, (377/840), (9/20), 0, (100264163/10000000000), (4816962217/2500000000), (39062500000000000000/301060138590763926417), 2⟩],
   (4712596875000/10852111286029)⟩

theorem checked2 : input2.check 15 strip377Cell2 strip377Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(53/64),
   [],
   [⟨7, (377/840), (9/20), 0, (100264163/10000000000), (4816962217/2500000000), (39062500000000000000/301060138590763926417), 2⟩],
   [⟨7, (377/840), (9/20), (1/2), (2529386799/5000000000), (4816962217/2500000000), (39062500000000000000/100353379530254642139), 3⟩],
   (9046927687302156897/16695555824660000000)⟩

theorem checked3 : input3.check 15 strip377Cell3 strip377Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip377Box1.domain 15)
  | 2 => some ⟨strip377Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip377Cell3, input3.certify checked3⟩
  | _ => none

theorem covers1 : strip377Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip377
