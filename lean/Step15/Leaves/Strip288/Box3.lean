module

public import Step15.CountPlacement.Strip288

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip288

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input40 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨5, (12/35), (577/1680), 0, 0, (2298910287/1250000000), (-10625000000000000000000/128738976048838319279381), 2⟩, ⟨5, (577/1680), (289/840), 0, 0, (18398866333/10000000000), (-11250000000000000000000/128792064309649282876691), 2⟩],
   [⟨5, (12/35), (289/840), (1/2), (5043629/10000000), (18398866333/10000000000), (37109375000000000000/201237600526239719169), 2⟩],
   (218175781250/327518312283)⟩

theorem checked40 : input40.check 15 strip288Cell40 strip288Box3.domain := by decide +kernel

def input41 : CountLeafInput :=
  ⟨(11/16),
   [1],
   [⟨6, (12/35), (289/840), (-1/2), (-4199826649/10000000000), (18398866333/10000000000), (37109375000000000000/201237600526239719169), 3⟩],
   [⟨6, (12/35), (289/840), 0, (330642847/2500000000), (18398866333/10000000000), (91796875000000000000/201237600526239719169), 3⟩],
   (2908735714660704019/2794822931481600000)⟩

theorem checked41 : input41.check 15 strip288Cell41 strip288Box3.domain := by decide +kernel

def lookup3 : ℕ → Option (CertifiedRectangle strip288Box3.domain 15)
  | 40 => some ⟨strip288Cell40, input40.certify checked40⟩
  | 41 => some ⟨strip288Cell41, input41.certify checked41⟩
  | _ => none

theorem covers3 : strip288Box3.checkLeaves lookup3 := by decide +kernel

end Sharp.Step15.Leaves.Strip288
