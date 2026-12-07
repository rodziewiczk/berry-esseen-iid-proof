module

public import Step15.CountPlacement.Strip316

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip316

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input4 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨6, (79/210), (317/840), (-1/2), (-493661619/1000000000), (3754713591/2000000000), (-5625000000000000000000/65707487834713701106249), 2⟩],
   [⟨6, (79/210), (317/840), 0, (138884967/5000000000), (3754713591/2000000000), (742187500000000000000/4106717990517881776149), 3⟩],
   (24855468750/39662602891)⟩

theorem checked4 : input4.check 15 strip316Cell4 strip316Box2.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨6, (79/210), (317/840), 0, (138884967/5000000000), (3754713591/2000000000), (742187500000000000000/4106717990517881776149), 3⟩],
   [⟨6, (79/210), (317/840), (1/2), (5240227251/10000000000), (3754713591/2000000000), (39062500000000000000/87376978521657059067), 3⟩],
   (21339312258156437601/25384065850240000000)⟩

theorem checked5 : input5.check 15 strip316Cell5 strip316Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip316Box2.domain 15)
  | 4 => some ⟨strip316Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip316Cell5, input5.certify checked5⟩
  | _ => none

theorem covers2 : strip316Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip316
