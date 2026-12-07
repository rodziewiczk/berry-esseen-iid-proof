module

public import Step16.CountPlacement.Strip361

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip361

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(35/32),
   [],
   [⟨6, (361/840), (181/420), 0, (37109083/5000000000), (1238023693/625000000), (-47000000000/103993990191), 3⟩],
   [⟨6, (361/840), (181/420), (1/2), (526827729/1000000000), (1238023693/625000000), (-20750000000/103993990191), 2⟩],
   (-577095794628726348708382227308039353821/983397432821568367848671875000000000000)⟩

theorem checked0 : input0.check 16 strip361Cell0 strip361Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨7, (361/840), (181/420), (-1/2), (-2553388677/5000000000), (1238023693/625000000), (-20750000000/103993990191), 2⟩],
   [⟨7, (361/840), (241/560), 0, 0, (19805044709/10000000000), (4000000000000000000000/69317656492017329414123), 2⟩, ⟨7, (241/560), (181/420), 0, 0, (1238023693/625000000), (5500000000000000000000/103993990212025998497553), 2⟩],
   (43565340000000/214005431272249)⟩

theorem checked1 : input1.check 16 strip361Cell1 strip361Box0.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(55/64),
   [],
   [⟨7, (361/840), (241/560), 0, 0, (19805044709/10000000000), (4000000000000000000000/69317656492017329414123), 2⟩, ⟨7, (241/560), (181/420), 0, 0, (1238023693/625000000), (5500000000000000000000/103993990212025998497553), 2⟩],
   [⟨7, (361/840), (181/420), (1/2), (155244509/312500000), (1238023693/625000000), (31750000000000000000000/103993990212025998497553), 3⟩],
   (348100106150579708331/535013578180622500000)⟩

theorem checked2 : input2.check 16 strip361Cell2 strip361Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip361Box0.domain 16)
  | 0 => some ⟨strip361Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip361Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip361Cell2, input2.certify checked2⟩
  | _ => none

theorem covers0 : strip361Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Step16.Leaves.Strip361
