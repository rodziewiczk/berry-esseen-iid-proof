module

public import Step16.CountPlacement.Strip407

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip407

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(17/16),
   [0],
   [⟨7, (407/840), (17/35), 0, (69046447/10000000000), (19991835069/10000000000), (-13500000000/34985711369), 3⟩],
   [⟨7, (407/840), (17/35), (1/2), (1057861377/2000000000), (19991835069/10000000000), (-4750000000/34985711369), 2⟩],
   (-134425471815887018288519402485924480301/337415147307490629238984375000000000000)⟩

theorem checked0 : input0.check 16 strip407Cell0 strip407Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(27/32),
   [1],
   [⟨8, (407/840), (17/35), (-1/2), (-4998045577/10000000000), (19991835069/10000000000), (-4750000000/34985711369), 2⟩],
   [⟨8, (407/840), (17/35), 0, (108097949/10000000000), (19991835069/10000000000), (1000000000000000000000/8746427844002186606961), 2⟩],
   (348522720000000/880732803569531)⟩

theorem checked1 : input1.check 16 strip407Cell1 strip407Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(27/32),
   [0],
   [⟨8, (407/840), (17/35), 0, (108097949/10000000000), (19991835069/10000000000), (1000000000000000000000/8746427844002186606961), 2⟩],
   [⟨8, (407/840), (17/35), (1/2), (202621153/400000000), (19991835069/10000000000), (1062500000000000000000/2915475948000728868987), 3⟩],
   (234353114435454287301/550458002230956875000)⟩

theorem checked2 : input2.check 16 strip407Cell2 strip407Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip407Box0.domain 16)
  | 0 => some ⟨strip407Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip407Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip407Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip407Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip407
