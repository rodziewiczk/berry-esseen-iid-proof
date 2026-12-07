module

public import Step15.CountPlacement.Strip310

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip310

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(63/64),
   [(-3/8), (2211/2048)],
   [⟨5, (31/84), (207/560), 0, 0, (18695200533/10000000000), (-38125000000000000000000/130866403724990750812429), 2⟩, ⟨5, (207/560), (311/840), 0, 0, (9350705483/5000000000), (-9687500000000000000000/32727469189638525929263), 2⟩],
   [⟨5, (31/84), (311/840), (1/4), (2452679537/10000000000), (9350705483/5000000000), (-5312500000000000000000/32727469189638525929263), 2⟩],
   (-1053422038851307164236481343344852651/2245166687761753879296875000000000000)⟩

theorem checked2 : input2.check 15 strip310Cell2 strip310Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(63/64),
   [0],
   [⟨5, (31/84), (311/840), (1/4), (2452679537/10000000000), (9350705483/5000000000), (-5312500000000000000000/32727469189638525929263), 2⟩],
   [⟨5, (31/84), (311/840), (1/2), (1006681617/2000000000), (9350705483/5000000000), (-937500000000000000000/32727469189638525929263), 2⟩],
   (-339575982637500000/5747626720670089931)⟩

theorem checked3 : input3.check 15 strip310Cell3 strip310Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(49/64),
   [],
   [⟨6, (31/84), (311/840), (-1/2), (-4836697513/10000000000), (9350705483/5000000000), (-937500000000000000000/32727469189638525929263), 2⟩],
   [⟨6, (31/84), (311/840), 0, (88043779/2000000000), (9350705483/5000000000), (976562500000000000000/4090933649553087122667), 3⟩],
   (69966979044977973231/198206123484350000000)⟩

theorem checked4 : input4.check 15 strip310Cell4 strip310Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip310Box1.domain 15)
  | 2 => some ⟨strip310Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip310Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip310Cell4, input4.certify checked4⟩
  | _ => none

theorem covers1 : strip310Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip310
