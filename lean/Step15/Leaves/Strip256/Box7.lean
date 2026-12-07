module

public import Step15.CountPlacement.Strip256

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip256

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input37 : CountLeafInput :=
  ⟨(3/4),
   [1],
   [⟨5, (32/105), (257/840), (-3/4), (-3619429901/5000000000), (17847080499/10000000000), (-23750000000000000000000/124929563463977626356681), 2⟩],
   [⟨5, (32/105), (257/840), (-1/2), (-4577471379/10000000000), (17847080499/10000000000), (-6250000000000000000000/124929563463977626356681), 2⟩],
   (-43429230253026955243032738654694594859/326038556195390070016000000000000000000)⟩

theorem checked37 : input37.check 15 strip256Cell37 strip256Box7.domain := by decide +kernel

def input38 : CountLeafInput :=
  ⟨(3/4),
   [],
   [⟨5, (32/105), (257/840), (-1/2), (-4577471379/10000000000), (17847080499/10000000000), (-6250000000000000000000/124929563463977626356681), 2⟩],
   [⟨5, (32/105), (257/840), 0, (747374103/10000000000), (17847080499/10000000000), (89843750000000000000/390404885909752395171), 3⟩],
   (217580349964989987423/573480541245440000000)⟩

theorem checked38 : input38.check 15 strip256Cell38 strip256Box7.domain := by decide +kernel

def lookup7 : ℕ → Option (CertifiedRectangle strip256Box7.domain 15)
  | 37 => some ⟨strip256Cell37, input37.certify checked37⟩
  | 38 => some ⟨strip256Cell38, input38.certify checked38⟩
  | _ => none

theorem covers7 : strip256Box7.checkLeaves lookup7 := by decide +kernel

end Sharp.Step15.Leaves.Strip256
