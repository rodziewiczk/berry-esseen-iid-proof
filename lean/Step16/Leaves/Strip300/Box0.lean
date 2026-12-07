module

public import Step16.CountPlacement.Strip300

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip300

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(33/32),
   [],
   [⟨5, (5/14), (43/120), (-1/2), (-230470553/500000000), (9590214921/5000000000), (-462500000/719266119), 4⟩],
   [⟨5, (5/14), (43/120), 0, (34742751/10000000000), (9590214921/5000000000), (-25000000/65387829), 3⟩],
   (-137597880616789029188963727966473151/121506782921767775000000000000000000)⟩

theorem checked0 : input0.check 16 strip300Cell0 strip300Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(33/32),
   [],
   [⟨5, (5/14), (43/120), 0, (34742751/10000000000), (9590214921/5000000000), (-25000000/65387829), 3⟩],
   [⟨5, (5/14), (43/120), (1/4), (1273662227/5000000000), (9590214921/5000000000), (-181250000/719266119), 2⟩],
   (-32444560135000000/43742441851836399)⟩

theorem checked1 : input1.check 16 strip300Cell1 strip300Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(33/32),
   [0],
   [⟨5, (5/14), (43/120), (1/4), (1273662227/5000000000), (9590214921/5000000000), (-181250000/719266119), 2⟩],
   [⟨5, (5/14), (43/120), (1/2), (1028736329/2000000000), (9590214921/5000000000), (-87500000/719266119), 2⟩],
   (-3015075804367572102415943/4999136211638445600000000)⟩

theorem checked2 : input2.check 16 strip300Cell2 strip300Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip300Box0.domain 16)
  | 0 => some ⟨strip300Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip300Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip300Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip300Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip300
