module

public import Step15.CountPlacement.Strip256

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip256

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input41 : CountLeafInput :=
  ⟨(3/4),
   [],
   [⟨5, (32/105), (257/840), (-1/4), (-1897397413/10000000000), (17847080499/10000000000), (3906250000000000000/43378320656639155019), 2⟩],
   [⟨5, (32/105), (257/840), 0, (747374103/10000000000), (17847080499/10000000000), (89843750000000000000/390404885909752395171), 3⟩],
   (196358203125/224015836424)⟩

theorem checked41 : input41.check 15 strip256Cell41 strip256Box9.domain := by decide +kernel

def input42 : CountLeafInput :=
  ⟨(3/4),
   [],
   [⟨5, (32/105), (257/840), 0, (747374103/10000000000), (17847080499/10000000000), (89843750000000000000/390404885909752395171), 3⟩],
   [⟨5, (32/105), (257/840), (1/2), (1432936351/2500000000), (17847080499/10000000000), (66406250000000000000/130134961969917465057), 4⟩],
   (208546664966968452327/143370135311360000000)⟩

theorem checked42 : input42.check 15 strip256Cell42 strip256Box9.domain := by decide +kernel

def lookup9 : ℕ → Option (CertifiedRectangle strip256Box9.domain 15)
  | 41 => some ⟨strip256Cell41, input41.certify checked41⟩
  | 42 => some ⟨strip256Cell42, input42.certify checked42⟩
  | _ => none

theorem covers9 : strip256Box9.checkLeaves lookup9 := by decide +kernel

end Sharp.Step15.Leaves.Strip256
