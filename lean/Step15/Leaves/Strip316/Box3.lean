module

public import Step15.CountPlacement.Strip316

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip316

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input6 : CountLeafInput :=
  ⟨(25/32),
   [(3/2)],
   [⟨6, (79/210), (317/840), (-1/2), (-493661619/1000000000), (3754713591/2000000000), (-5625000000000000000000/65707487834713701106249), 2⟩],
   [⟨6, (79/210), (317/840), 0, (138884967/5000000000), (3754713591/2000000000), (742187500000000000000/4106717990517881776149), 3⟩],
   (24855468750/39662602891)⟩

theorem checked6 : input6.check 15 strip316Cell6 strip316Box3.domain := by decide +kernel

def input7 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨6, (79/210), (317/840), 0, (138884967/5000000000), (3754713591/2000000000), (742187500000000000000/4106717990517881776149), 3⟩],
   [⟨6, (79/210), (317/840), (1/2), (5240227251/10000000000), (3754713591/2000000000), (39062500000000000000/87376978521657059067), 3⟩],
   (8718169128370622613/6346016462560000000)⟩

theorem checked7 : input7.check 15 strip316Cell7 strip316Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip316Box3.domain 15)
  | 6 => some ⟨strip316Cell6, input6.certify checked6⟩
  | 7 => some ⟨strip316Cell7, input7.certify checked7⟩
  | _ => none

theorem covers3 : strip316Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step15.Leaves.Strip316
