module

public import Eighteen.CountPlacement.Strip246

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip246

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(29/32),
   [1],
   [⟨5, (41/140), (247/840), (-3/4), (-1398292181/2000000000), (19330041651/10000000000), (-7300000000000000000000/13531029153679091863683), 3⟩],
   [⟨5, (41/140), (247/840), (-1/2), (-4730072907/10000000000), (19330041651/10000000000), (-1850000000000000000000/4510343051226363954561), 3⟩],
   (-18552819343244767660996163642474289/13805157298467478000000000000000000)⟩

theorem checked0 : input0.check 18 strip246Cell0 strip246Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(29/32),
   [1],
   [⟨5, (41/140), (247/840), (-1/2), (-4730072907/10000000000), (19330041651/10000000000), (-1850000000000000000000/4510343051226363954561), 3⟩],
   [⟨5, (41/140), (247/840), (-3/8), (-887794897/2500000000), (19330041651/10000000000), (-4675000000000000000000/13531029153679091863683), 2⟩],
   (-782773846006250000/683355286274140161)⟩

theorem checked1 : input1.check 18 strip246Cell1 strip246Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨5, (41/140), (247/840), (-3/8), (-887794897/2500000000), (19330041651/10000000000), (-4675000000000000000000/13531029153679091863683), 2⟩],
   [⟨5, (41/140), (247/840), (-1/4), (-2345660013/10000000000), (19330041651/10000000000), (-3800000000000000000000/13531029153679091863683), 2⟩],
   (-530424536009375000/559108870587932859)⟩

theorem checked2 : input2.check 18 strip246Cell2 strip246Box0.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨5, (41/140), (247/840), (-1/4), (-2345660013/10000000000), (19330041651/10000000000), (-3800000000000000000000/13531029153679091863683), 2⟩],
   [⟨5, (41/140), (247/840), 0, (31654799/2500000000), (19330041651/10000000000), (-2050000000000000000000/13531029153679091863683), 2⟩],
   (-21888775515290301674147/34167764313707008050000)⟩

theorem checked3 : input3.check 18 strip246Cell3 strip246Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip246Box0.domain 18)
  | 0 => some ⟨strip246Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip246Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip246Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip246Cell3, input3.certify checked3⟩
  | _ => none

theorem covers0 : strip246Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip246
