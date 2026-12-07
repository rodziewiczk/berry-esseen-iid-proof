module

public import Step15.CountPlacement.Strip309

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip309

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(63/64),
   [(-1/4), (5411/4096)],
   [⟨5, (103/280), (31/84), (1/8), (588360267/5000000000), (18688959599/10000000000), (-14375000000000000000000/65411358583054777411741), 2⟩],
   [⟨5, (103/280), (31/84), (1/4), (2448801643/10000000000), (18688959599/10000000000), (-10000000000000000000000/65411358583054777411741), 2⟩],
   (-547914162767821489436215251016413873/1243966272510999108162500000000000000)⟩

theorem checked2 : input2.check 15 strip309Cell2 strip309Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(63/64),
   [0],
   [⟨5, (103/280), (31/84), (1/4), (2448801643/10000000000), (18688959599/10000000000), (-10000000000000000000000/65411358583054777411741), 2⟩],
   [⟨5, (103/280), (31/84), (1/2), (2513256187/5000000000), (18688959599/10000000000), (-1250000000000000000000/65411358583054777411741), 2⟩],
   (-2948189975390625000/99517301800879928653)⟩

theorem checked3 : input3.check 15 strip309Cell3 strip309Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(49/64),
   [],
   [⟨6, (103/280), (31/84), (-1/2), (-2408662067/5000000000), (18688959599/10000000000), (-1250000000000000000000/65411358583054777411741), 2⟩],
   [⟨6, (103/280), (31/84), 0, (235107109/5000000000), (18688959599/10000000000), (1015625000000000000000/4088209912289194266477), 3⟩],
   (9713289233593087933/27473103789386250000)⟩

theorem checked4 : input4.check 15 strip309Cell4 strip309Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip309Box1.domain 15)
  | 2 => some ⟨strip309Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip309Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip309Cell4, input4.certify checked4⟩
  | _ => none

theorem covers1 : strip309Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip309
