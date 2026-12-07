module

public import Step15.CountPlacement.Strip316

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip316

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input2 : CountLeafInput :=
  ⟨(65/64),
   [0],
   [⟨5, (79/210), (317/840), (1/4), (77809799/312500000), (3754713591/2000000000), (-14375000000000000000000/65707487834713701106249), 2⟩],
   [⟨5, (79/210), (317/840), (1/2), (2544575833/5000000000), (3754713591/2000000000), (-5625000000000000000000/65707487834713701106249), 2⟩],
   (-56636948366472152149646294307828633/242822159547628520948000000000000000)⟩

theorem checked2 : input2.check 15 strip316Cell2 strip316Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(25/32),
   [],
   [⟨6, (79/210), (317/840), (-1/2), (-493661619/1000000000), (3754713591/2000000000), (-5625000000000000000000/65707487834713701106249), 2⟩],
   [⟨6, (79/210), (317/840), 0, (138884967/5000000000), (3754713591/2000000000), (742187500000000000000/4106717990517881776149), 3⟩],
   (446347092619610721/1269203292512000000)⟩

theorem checked3 : input3.check 15 strip316Cell3 strip316Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip316Box1.domain 15)
  | 2 => some ⟨strip316Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip316Cell3, input3.certify checked3⟩
  | _ => none

theorem covers1 : strip316Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip316
