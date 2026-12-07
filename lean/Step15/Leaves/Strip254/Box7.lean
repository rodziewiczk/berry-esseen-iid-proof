module

public import Step15.CountPlacement.Strip254

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip254

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input94 : CountLeafInput :=
  ⟨(47/64),
   [(5/4)],
   [⟨5, (127/420), (17/56), (-3/4), (-721156501/1000000000), (8903984003/5000000000), (-21250000000000000000000/124655776020239132748583), 2⟩],
   [⟨5, (127/420), (17/56), (-1/2), (-4525054729/10000000000), (8903984003/5000000000), (-3750000000000000000000/124655776020239132748583), 2⟩],
   (-8301586250986943476339051175607153/124065990018134987576000000000000000)⟩

theorem checked94 : input94.check 15 strip254Cell94 strip254Box7.domain := by decide +kernel

def input95 : CountLeafInput :=
  ⟨(47/64),
   [],
   [⟨5, (127/420), (17/56), (-1/2), (-4525054729/10000000000), (8903984003/5000000000), (-3750000000000000000000/124655776020239132748583), 2⟩],
   [⟨5, (127/420), (17/56), 0, (827154377/10000000000), (8903984003/5000000000), (119209289550781250/475524048032311257), 3⟩],
   (579312744975886803/1519165884781280000)⟩

theorem checked95 : input95.check 15 strip254Cell95 strip254Box7.domain := by decide +kernel

def lookup7 : ℕ → Option (CertifiedRectangle strip254Box7.domain 15)
  | 94 => some ⟨strip254Cell94, input94.certify checked94⟩
  | 95 => some ⟨strip254Cell95, input95.certify checked95⟩
  | _ => none

theorem covers7 : strip254Box7.checkLeaves lookup7 := by decide +kernel

end Sharp.Step15.Leaves.Strip254
