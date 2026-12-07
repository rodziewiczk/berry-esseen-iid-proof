module

public import Step16.CountPlacement.Strip270

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip270

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(37/32),
   [0],
   [⟨4, (9/28), (271/840), (1/4), (1594432391/5000000000), (18699133573/10000000000), (-47875000000/98170451253), 3⟩],
   [⟨4, (9/28), (271/840), (1/2), (2911842811/5000000000), (18699133573/10000000000), (-34750000000/98170451253), 3⟩],
   (-32875004267992450331232469123335553953/30406173612017561300000000000000000000)⟩

theorem checked0 : input0.check 16 strip270Cell0 strip270Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨5, (9/28), (271/840), (-1/2), (-4881367741/10000000000), (18699133573/10000000000), (-34750000000/98170451253), 3⟩],
   [⟨5, (9/28), (271/840), 0, (13708187/2500000000), (18699133573/10000000000), (-8500000000/98170451253), 2⟩],
   (-22172321158889329387883/36007310856336585750000)⟩

theorem checked1 : input1.check 16 strip270Cell1 strip270Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip270Box0.domain 16)
  | 0 => some ⟨strip270Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip270Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip270Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip270
