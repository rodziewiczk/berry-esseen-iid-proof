module

public import Step15.CountPlacement.Strip256

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip256

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input39 : CountLeafInput :=
  ⟨(3/4),
   [],
   [⟨5, (32/105), (257/840), (-1/2), (-4577471379/10000000000), (17847080499/10000000000), (-6250000000000000000000/124929563463977626356681), 2⟩],
   [⟨5, (32/105), (257/840), 0, (747374103/10000000000), (17847080499/10000000000), (89843750000000000000/390404885909752395171), 3⟩],
   (196358203125/224015836424)⟩

theorem checked39 : input39.check 15 strip256Cell39 strip256Box8.domain := by decide +kernel

def input40 : CountLeafInput :=
  ⟨(3/4),
   [],
   [⟨5, (32/105), (257/840), 0, (747374103/10000000000), (17847080499/10000000000), (89843750000000000000/390404885909752395171), 3⟩],
   [⟨5, (32/105), (257/840), (1/2), (1432936351/2500000000), (17847080499/10000000000), (66406250000000000000/130134961969917465057), 4⟩],
   (80880914164612654449/57348054124544000000)⟩

theorem checked40 : input40.check 15 strip256Cell40 strip256Box8.domain := by decide +kernel

def lookup8 : ℕ → Option (CertifiedRectangle strip256Box8.domain 15)
  | 39 => some ⟨strip256Cell39, input39.certify checked39⟩
  | 40 => some ⟨strip256Cell40, input40.certify checked40⟩
  | _ => none

theorem covers8 : strip256Box8.checkLeaves lookup8 := by decide +kernel

end Sharp.Step15.Leaves.Strip256
