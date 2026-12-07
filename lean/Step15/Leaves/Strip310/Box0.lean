module

public import Step15.CountPlacement.Strip310

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip310

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨5, (31/84), (311/840), (-1/2), (-1201481313/2500000000), (9350705483/5000000000), (-18437500000000000000000/32727469189638525929263), 3⟩],
   [⟨5, (31/84), (207/560), 0, 0, (18695200533/10000000000), (-38125000000000000000000/130866403724990750812429), 2⟩, ⟨5, (207/560), (311/840), 0, 0, (9350705483/5000000000), (-9687500000000000000000/32727469189638525929263), 2⟩],
   (-900456849904332436826194515663427883499/1060145116546976441177500000000000000000)⟩

theorem checked0 : input0.check 15 strip310Cell0 strip310Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨5, (31/84), (207/560), 0, 0, (18695200533/10000000000), (-38125000000000000000000/130866403724990750812429), 2⟩, ⟨5, (207/560), (311/840), 0, 0, (9350705483/5000000000), (-9687500000000000000000/32727469189638525929263), 2⟩],
   [⟨5, (31/84), (311/840), (1/2), (1006681617/2000000000), (9350705483/5000000000), (-937500000000000000000/32727469189638525929263), 2⟩],
   (-3301982636843972014824933/5471716730565039696400000)⟩

theorem checked1 : input1.check 15 strip310Cell1 strip310Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip310Box0.domain 15)
  | 0 => some ⟨strip310Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip310Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip310Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip310
