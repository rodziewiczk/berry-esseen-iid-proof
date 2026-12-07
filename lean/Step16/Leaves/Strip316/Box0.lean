module

public import Step16.CountPlacement.Strip316

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip316

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(9/8),
   [(-1/4), (10339/8192)],
   [⟨5, (79/210), (317/840), 0, (290328321/10000000000), (1938925761/1000000000), (-27250000000/50896801221), 3⟩],
   [⟨5, (79/210), (317/840), (1/2), (5449105971/10000000000), (1938925761/1000000000), (-14125000000/50896801221), 2⟩],
   (-35310786373040179285158066635682018486357/43395887945024704575200000000000000000000)⟩

theorem checked0 : input0.check 16 strip316Cell0 strip316Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨6, (79/210), (317/840), (-1/2), (-2536042041/5000000000), (1938925761/1000000000), (-14125000000/50896801221), 2⟩],
   [⟨6, (79/210), (211/560), 0, 0, (9691609563/5000000000), (-500000000/33920633467), 2⟩, ⟨6, (211/560), (317/840), 0, 0, (1938925761/1000000000), (-1000000000/50896801221), 2⟩],
   (-1667165023912500000/54244859931280880719)⟩

theorem checked1 : input1.check 16 strip316Cell1 strip316Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨6, (79/210), (211/560), 0, 0, (9691609563/5000000000), (-500000000/33920633467), 2⟩, ⟨6, (211/560), (317/840), 0, 0, (1938925761/1000000000), (-1000000000/50896801221), 2⟩],
   [⟨6, (79/210), (317/840), (1/2), (2487218649/5000000000), (1938925761/1000000000), (97000000000000000000000/407174409852101793602463), 3⟩],
   (823749001844191731/2538406585024000000)⟩

theorem checked2 : input2.check 16 strip316Cell2 strip316Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip316Box0.domain 16)
  | 0 => some ⟨strip316Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip316Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip316Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip316Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip316
