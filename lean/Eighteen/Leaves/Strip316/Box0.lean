module

public import Eighteen.CountPlacement.Strip316

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip316

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(67/64),
   [],
   [⟨6, (79/210), (211/560), 0, 0, (1284938033/625000000), (-18250000000000000000000/47971019893314875737191), 2⟩, ⟨6, (211/560), (317/840), 0, 0, (5141353327/2500000000), (-9250000000000000000000/23992982189380288685811), 2⟩],
   [⟨6, (79/210), (317/840), (1/2), (5102182671/10000000000), (5141353327/2500000000), (-10250000000000000000000/71978946568140866057433), 2⟩],
   (-27960369705217299093476921348726978109/63880581311967779162500000000000000000)⟩

theorem checked0 : input0.check 18 strip316Cell0 strip316Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨7, (79/210), (317/840), (-1/2), (-1012932171/2000000000), (5141353327/2500000000), (-10250000000000000000000/71978946568140866057433), 2⟩],
   [⟨7, (79/210), (317/840), 0, (7099511/1250000000), (5141353327/2500000000), (181250000000000000000/1799473664575176851569), 2⟩],
   (15907500000/39662602891)⟩

theorem checked1 : input1.check 18 strip316Cell1 strip316Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨7, (79/210), (317/840), 0, (7099511/1250000000), (5141353327/2500000000), (181250000000000000000/1799473664575176851569), 2⟩],
   [⟨7, (79/210), (317/840), (1/2), (315594003/625000000), (5141353327/2500000000), (56250000000000000000/163588514961379713779), 3⟩],
   (5415944587535430459/6346016462560000000)⟩

theorem checked2 : input2.check 18 strip316Cell2 strip316Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip316Box0.domain 18)
  | 0 => some ⟨strip316Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip316Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip316Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip316Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip316
