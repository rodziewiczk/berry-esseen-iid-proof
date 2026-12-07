module

public import Seventeen.CountPlacement.Strip249

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Seventeen.Leaves.Strip249

open Sharp.Seventeen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨5, (83/280), (25/84), (-1/2), (-1197162271/2500000000), (18851294789/10000000000), (-29375000000000000000000/98969297633699402269437), 2⟩],
   [⟨5, (83/280), (25/84), 0, (52106231/2500000000), (18851294789/10000000000), (-3125000000000000000000/98969297633699402269437), 2⟩],
   (-43679002648574021166762147706248904307/586148856483108806127500000000000000000)⟩

theorem checked2 : input2.check 17 strip249Cell2 strip249Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨5, (83/280), (25/84), 0, (52106231/2500000000), (18851294789/10000000000), (-3125000000000000000000/98969297633699402269437), 2⟩],
   [⟨5, (83/280), (25/84), (1/8), (1477682747/10000000000), (18851294789/10000000000), (125000000000000000000/3598883551104353104887), 2⟩],
   (79790000000/444476868917)⟩

theorem checked3 : input3.check 17 strip249Cell3 strip249Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨5, (83/280), (25/84), (1/8), (1477682747/10000000000), (18851294789/10000000000), (125000000000000000000/3598883551104353104887), 2⟩],
   [⟨5, (83/280), (25/84), (3/16), (2111564751/10000000000), (18851294789/10000000000), (2687500000000000000000/39587719062147884153757), 2⟩],
   (4986875000/16065428997)⟩

theorem checked4 : input4.check 17 strip249Cell4 strip249Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(43/64),
   [(5/4)],
   [⟨6, (83/280), (25/84), (-13/16), (-7494106891/10000000000), (18851294789/10000000000), (2687500000000000000000/39587719062147884153757), 2⟩],
   [⟨6, (83/280), (25/84), (-3/4), (-3371770207/5000000000), (18851294789/10000000000), (4000000000000000000000/39587719062147884153757), 2⟩],
   (3087949826377831149/8889537378340000000)⟩

theorem checked5 : input5.check 17 strip249Cell5 strip249Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip249Box1.domain 17)
  | 2 => some ⟨strip249Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip249Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip249Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip249Cell5, input5.certify checked5⟩
  | _ => none

theorem covers1 : strip249Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Seventeen.Leaves.Strip249
