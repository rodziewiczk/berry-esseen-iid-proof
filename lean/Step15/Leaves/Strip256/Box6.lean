module

public import Step15.CountPlacement.Strip256

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip256

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input36 : CountLeafInput :=
  ⟨(3/4),
   [(5/4)],
   [⟨5, (32/105), (257/840), (-3/4), (-3619429901/5000000000), (17847080499/10000000000), (-23750000000000000000000/124929563463977626356681), 2⟩],
   [⟨5, (32/105), (257/840), (-1/2), (-4577471379/10000000000), (17847080499/10000000000), (-6250000000000000000000/124929563463977626356681), 2⟩],
   (-484146595952476706581547415934590102083441407020567/2877444758178716443250000000000000000000000000000000)⟩

theorem checked36 : input36.check 15 strip256Cell36 strip256Box6.domain := by decide +kernel

def lookup6 : ℕ → Option (CertifiedRectangle strip256Box6.domain 15)
  | 36 => some ⟨strip256Cell36, input36.certify checked36⟩
  | _ => none

theorem covers6 : strip256Box6.checkLeaves lookup6 := by decide +kernel

end Sharp.Step15.Leaves.Strip256
