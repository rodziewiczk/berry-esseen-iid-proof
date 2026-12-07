module

public import Step15.CountPlacement.Strip254

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip254

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input96 : CountLeafInput :=
  ⟨(47/64),
   [],
   [⟨5, (127/420), (17/56), (-1/2), (-4525054729/10000000000), (8903984003/5000000000), (-3750000000000000000000/124655776020239132748583), 2⟩],
   [⟨5, (127/420), (17/56), 0, (827154377/10000000000), (8903984003/5000000000), (119209289550781250/475524048032311257), 3⟩],
   (9076112500000/9494786779883)⟩

theorem checked96 : input96.check 15 strip254Cell96 strip254Box8.domain := by decide +kernel

def input97 : CountLeafInput :=
  ⟨(47/64),
   [],
   [⟨5, (127/420), (17/56), 0, (827154377/10000000000), (8903984003/5000000000), (119209289550781250/475524048032311257), 3⟩],
   [⟨5, (127/420), (17/56), (1/2), (116141463/200000000), (8903984003/5000000000), (252723693847656250/475524048032311257), 4⟩],
   (6925288894089869121/4747393389941500000)⟩

theorem checked97 : input97.check 15 strip254Cell97 strip254Box8.domain := by decide +kernel

def lookup8 : ℕ → Option (CertifiedRectangle strip254Box8.domain 15)
  | 96 => some ⟨strip254Cell96, input96.certify checked96⟩
  | 97 => some ⟨strip254Cell97, input97.certify checked97⟩
  | _ => none

theorem covers8 : strip254Box8.checkLeaves lookup8 := by decide +kernel

end Sharp.Step15.Leaves.Strip254
