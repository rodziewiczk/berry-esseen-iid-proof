module

public import Step15.CountPlacement.Strip288

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip288

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(37/32),
   [0],
   [⟨4, (12/35), (289/840), (1/4), (3146668333/10000000000), (18398866333/10000000000), (-63750000000000000000000/128792064309649282876691), 3⟩],
   [⟨4, (12/35), (289/840), (1/2), (1450841547/2500000000), (18398866333/10000000000), (-46250000000000000000000/128792064309649282876691), 3⟩],
   (-95317851045346838170499728596012042051/92683339512000718352000000000000000000)⟩

theorem checked0 : input0.check 15 strip288Cell0 strip288Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨5, (12/35), (289/840), (-1/2), (-4948000433/10000000000), (18398866333/10000000000), (-46250000000000000000000/128792064309649282876691), 3⟩],
   [⟨5, (12/35), (577/1680), 0, 0, (2298910287/1250000000), (-10625000000000000000000/128738976048838319279381), 2⟩, ⟨5, (577/1680), (289/840), 0, 0, (18398866333/10000000000), (-11250000000000000000000/128792064309649282876691), 2⟩],
   (-3553985163972007413353313/5931733728768045974528000)⟩

theorem checked1 : input1.check 15 strip288Cell1 strip288Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip288Box0.domain 15)
  | 0 => some ⟨strip288Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip288Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip288Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step15.Leaves.Strip288
