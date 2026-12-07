module

public import Step15.CountPlacement.Strip408

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip408

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(61/64),
   [1],
   [⟨7, (17/35), (2430105756866219/5000000000000000), (-1/2), (-4849023447/10000000000), (154858777/80000000), (-1580634541197314000000/3871469424127851107149), 3⟩],
   [⟨7, (17/35), (2430105756866219/5000000000000000), 0, (74824283/10000000000), (154858777/80000000), (-580634541197314000000/3871469424127851107149), 2⟩],
   (-15087830938745272585155003603005950943750000/33488952122585672853187866603550658888478273)⟩

theorem checked0 : input0.check 15 strip408Cell0 strip408Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(61/64),
   [],
   [⟨7, (17/35), (817/1680), 0, 0, (19357656271/10000000000), (-20625000000000000000000/135503593889411415296293), 2⟩, ⟨7, (817/1680), (409/840), 0, 0, (19358273997/10000000000), (-21250000000000000000000/135507917966873921717997), 2⟩],
   [⟨7, (17/35), (409/840), (1/2), (5054163819/10000000000), (19358273997/10000000000), (214843750000000000000/2117311218656559267741), 2⟩],
   (87270312500/254895897117)⟩

theorem checked1 : input1.check 15 strip408Cell1 strip408Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(3/4),
   [1],
   [⟨8, (17/35), (409/840), (-1/2), (-4648532427/10000000000), (19358273997/10000000000), (214843750000000000000/2117311218656559267741), 2⟩],
   [⟨8, (17/35), (409/840), 0, (156314977/2500000000), (19358273997/10000000000), (253906250000000000000/705770406218853089247), 3⟩],
   (52514613545140857971/122350030616160000000)⟩

theorem checked2 : input2.check 15 strip408Cell2 strip408Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip408Box0.domain 15)
  | 0 => some ⟨strip408Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip408Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip408Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip408Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip408
